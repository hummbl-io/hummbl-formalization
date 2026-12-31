"""Source identities for the top-level, layout-based declarations in frozen manifests."""
from __future__ import annotations

import hashlib
import re

VERSION = "statement-identity.v0.2"
# Lean 4 identifier continuation characters (Lean.isIdRest): letters/digits/_,
# prime ('), ?, !, and common Unicode subscript letters/digits.
_ID_REST = r"\w'?!\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a"
LEXEME = re.compile(
    rf'''--|/-|(?<![{_ID_REST}])r(?P<hashes>#*)"|!"|"(?:\\.|[^"\\])*"|(?<![{_ID_REST}])'(?:\\.|[^'\\\n])'|«[^»]*»|`\(''',
    re.S,
)
_QUOT_SCAN = re.compile(
    rf'''--|/-|(?<![{_ID_REST}])r(?P<hashes>#*)"|!"|"(?:\\.|[^"\\])*"|(?<![{_ID_REST}])'(?:\\.|[^'\\\n])'|«[^»]*»|[()]''',
    re.S,
)
_INTERP_EXPR_SCAN = re.compile(
    rf'''--|/-|(?<![{_ID_REST}])r(?P<hashes>#*)"|!"|"(?:\\.|[^"\\])*"|(?<![{_ID_REST}])'(?:\\.|[^'\\\n])'|«[^»]*»|[{{}}]''',
    re.S,
)
COMMENT_EDGE = re.compile(r"/-|-/")
COMMAND = re.compile(r"^(?=\S)", re.M)
DECL = re.compile(rf"(theorem|def)\s+([{_ID_REST}.]+)")
_BINDING_SCAN = re.compile(
    rf":=|(?<![{_ID_REST}.])let(?![{_ID_REST}.])|(?<![{_ID_REST}.])have(?![{_ID_REST}.])|(?<![{_ID_REST}.])where(?![{_ID_REST}.])|[([{{⦃⟨)\]}}⦄⟩]"
)
_INDENTED_SCOPE = re.compile(
    rf"^[ \t]+(?:namespace|section|noncomputable[ \t]+section|mutual|end)(?![{_ID_REST}.])",
    re.M,
)
_DEF_CONTINUATIONS = frozenset({"where", "termination_by", "decreasing_by"})
_SCOPE_IDENT = re.compile(rf"^[^\W\d][{_ID_REST}]*(?:\.[^\W\d][{_ID_REST}]*)*$")
_NON_SCOPE_IDENT = frozenset(
    {
        "in",
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "opaque",
        "axiom",
        "example",
        "structure",
        "inductive",
        "coinductive",
        "class",
        "instance",
        "private",
        "protected",
        "noncomputable",
        "partial",
        "unsafe",
        "meta",
        "local",
        "scoped",
        "open",
        "export",
        "variable",
        "universe",
        "attribute",
        "set_option",
        "import",
        "prelude",
        "namespace",
        "section",
        "mutual",
        "end",
        "macro",
        "macro_rules",
        "syntax",
        "elab",
        "elab_rules",
        "notation",
        "prefix",
        "infix",
        "infixl",
        "infixr",
        "postfix",
        "declare_syntax_cat",
        "initialize",
        "builtin_initialize",
        "deriving",
        "where",
        "termination_by",
        "decreasing_by",
        "run_cmd",
        "run_meta",
    }
)


def digest(module: str, name: str, statement: str) -> str:
    fields = (VERSION, module, name, statement)
    return hashlib.sha256("\0".join(fields).encode("utf-8")).hexdigest()


def _scan_block_comment_end(src: str, pos: int) -> int:
    depth = 1
    while depth:
        edge = COMMENT_EDGE.search(src, pos)
        if edge is None:
            raise ValueError("unterminated block comment")
        depth += 1 if edge[0] == "/-" else -1
        pos = edge.end()
    return pos


def _scan_raw_string_end(src: str, pos: int, hashes: str) -> int:
    closer = '"' + hashes
    close = src.find(closer, pos)
    if close < 0:
        raise ValueError("unterminated raw string")
    return close + len(closer)


def _scan_interp_expr_end(src: str, pos: int) -> int:
    """Scan from immediately after ``{`` inside an interpolated string to matching ``}``."""
    depth = 1
    while depth:
        match = _INTERP_EXPR_SCAN.search(src, pos)
        if match is None:
            raise ValueError("unterminated string interpolation")
        tok = match[0]
        pos = match.end()
        if tok == "--":
            nl = src.find("\n", pos)
            pos = len(src) if nl < 0 else nl
        elif tok == "/-":
            pos = _scan_block_comment_end(src, pos)
        elif match["hashes"] is not None:
            pos = _scan_raw_string_end(src, pos, match["hashes"])
        elif tok == '!"':
            pos = _scan_interpolated_string_end(src, pos)
        elif tok == "{":
            depth += 1
        elif tok == "}":
            depth -= 1
    return pos


def _scan_interpolated_string_end(src: str, pos: int) -> int:
    """Scan from immediately after ``!"`` to the closing ``"``."""
    while pos < len(src):
        ch = src[pos]
        if ch == "\\":
            if pos + 1 >= len(src):
                raise ValueError("unterminated interpolated string")
            pos += 2
        elif ch == '"':
            return pos + 1
        elif ch == "{":
            pos = _scan_interp_expr_end(src, pos + 1)
        else:
            pos += 1
    raise ValueError("unterminated interpolated string")


def _mask_interpolated_visible(src: str, start: int, end: int) -> str:
    """Keep interpolated string literal text visible while masking comments inside ``{...}``."""
    out = ['!"']
    pos = start + 2
    limit = end - 1
    while pos < limit:
        ch = src[pos]
        if ch == "\\":
            out.append(src[pos:pos + 2])
            pos += 2
        elif ch == "{":
            expr_end = _scan_interp_expr_end(src, pos + 1)
            out.append("{")
            out.append(code_mask(src[pos + 1:expr_end - 1], hide_literals=False))
            out.append("}")
            pos = expr_end
        else:
            out.append(ch)
            pos += 1
    out.append('"')
    return "".join(out)


def _scan_quotation_end(src: str, pos: int) -> int:
    """Scan from immediately after `` `( `` to the matching closing `` ) ``."""
    depth = 1
    while depth:
        match = _QUOT_SCAN.search(src, pos)
        if match is None:
            raise ValueError("unterminated syntax quotation")
        tok = match[0]
        pos = match.end()
        if tok == "--":
            nl = src.find("\n", pos)
            pos = len(src) if nl < 0 else nl
        elif tok == "/-":
            pos = _scan_block_comment_end(src, pos)
        elif match["hashes"] is not None:
            pos = _scan_raw_string_end(src, pos, match["hashes"])
        elif tok == '!"':
            pos = _scan_interpolated_string_end(src, pos)
        elif tok == "(":
            depth += 1
        elif tok == ")":
            depth -= 1
    return pos


def code_mask(src: str, *, hide_literals: bool = True) -> str:
    """Preserve offsets/newlines while hiding comments, literals, and syntax quotations."""
    parts = []
    pos = 0
    while match := LEXEME.search(src, pos):
        parts.append(src[pos:match.start()])
        token = match[0]
        end = match.end()
        if token == "--":
            end = src.find("\n", end)
            if end < 0:
                end = len(src)
        elif token == "/-":
            end = _scan_block_comment_end(src, end)
        elif match["hashes"] is not None:
            end = _scan_raw_string_end(src, end, match["hashes"])
        elif token == '!"':
            end = _scan_interpolated_string_end(src, end)
            if not hide_literals:
                parts.append(_mask_interpolated_visible(src, match.start(), end))
                pos = end
                continue
        elif token == "`(":
            end = _scan_quotation_end(src, end)
            if not hide_literals:
                # Validate quotation bounds, then continue scanning the interior so
                # comments inside syntax quotations are still masked.
                parts.append(token)
                pos = match.end()
                continue

        hidden = re.sub(r"[^\n]", " ", src[match.start():end])
        if token not in ("--", "/-"):
            # Retain token boundaries without interpreting text inside literals
            # or syntax quotations.
            hidden = "~" + hidden[1:-1] + "~" if hide_literals else src[match.start():end]
        parts.append(hidden)
        pos = end
    parts.append(src[pos:])
    return "".join(parts)


def _split_dotted_name(raw: str, keyword: str) -> list[str]:
    parts = raw.split(".")
    if not parts or any(not p for p in parts):
        raise ValueError(f"malformed {keyword} name: {raw!r}")
    return parts


def _is_scope_ident(token: str) -> bool:
    return (
        bool(_SCOPE_IDENT.match(token))
        and token not in _NON_SCOPE_IDENT
        and all(seg not in _NON_SCOPE_IDENT for seg in token.split("."))
    )


def _tokenize_with_lines(text: str) -> list[tuple[str, int]]:
    tokens: list[tuple[str, int]] = []
    line_no = 0
    last = 0
    for match in re.finditer(r"\S+", text):
        line_no += text.count("\n", last, match.start())
        tokens.append((match[0], line_no))
        last = match.start()
    return tokens


def _pop_scope_name(scopes: list[tuple[str, str]], target: str) -> None:
    parts = _split_dotted_name(target, "end")
    for part in reversed(parts):
        if not scopes:
            raise ValueError(f"unmatched end {target}")
        kind, name = scopes.pop()
        if kind == "mutual" or name != part:
            raise ValueError(
                f"mismatched end {target}: expected {name or kind!r}, got {part!r}"
            )


def _active_namespace(scopes: list[tuple[str, str]]) -> str:
    return ".".join(name for kind, name in scopes if kind == "namespace" and name)


def _extract_declaration(
    command: str,
    src_slice: str,
    expected_namespace: str,
    result: dict[str, str],
) -> None:
    match = DECL.match(command)
    if not match:
        return
    kind, name = match.groups()
    if kind == "theorem":
        # Default arguments can contain assignments inside binders.
        # Depth-0 let/have bindings consume exactly the next depth-0
        # ":=" — without this, a statement like "let ssAfter := f x"
        # truncates extraction mid-signature and leaves the conclusion
        # outside the frozen text (issue #102).
        depth = 0
        binding = 0
        for marker in _BINDING_SCAN.finditer(command):
            tok = marker[0]
            if tok in ("let", "have"):
                if depth == 0:
                    binding += 1
            elif tok == "where":
                if depth == 0:
                    raise ValueError(
                        f"no proof-boundary := before where clause for"
                        f" {expected_namespace}.{name}"
                    )
            elif tok == ":=":
                if depth == 0:
                    if binding:
                        binding -= 1
                    else:
                        command = command[:marker.start()].rstrip()
                        break
            else:
                depth += 1 if tok in "([{⦃⟨" else -1
        else:
            raise ValueError(
                f"no proof-boundary := for {expected_namespace}.{name}"
                " — statement may use a depth-0 let/have form the"
                " scanner cannot account for"
            )
    elif not name.startswith("Frontier."):
        return
    if name in result:
        raise ValueError(f"duplicate declaration {expected_namespace}.{name}")
    result[name] = src_slice[:len(command)]


def declarations(src: str, module: str, *, namespace: str | None = None) -> dict[str, str]:
    """Read complete theorem signatures and Frontier definitions in the module namespace."""
    code = code_mask(src)
    indented = _INDENTED_SCOPE.search(code)
    if indented is not None:
        raise ValueError(
            f"unsupported indented scope command: {indented.group(0).strip()!r}"
        )

    parts = module.removesuffix(".lean").split("/")
    if parts[-1].startswith("Base120_"):
        parts[-1:] = parts[-1].split("_", 1)
    expected_namespace = namespace if namespace is not None else ".".join(parts)
    starts = [m.start() for m in COMMAND.finditer(code)] + [len(code)]

    # Merge column-0 continuation blocks (`|`, `termination_by`, `decreasing_by`,
    # `where`) only into preceding `def` spans so auxiliary definitions and equation
    # arms on `def Frontier.*` remain inside their frozen body, while equation-
    # compiler theorems without their own `:=` cannot borrow a `where` helper's `:=`.
    spans: list[tuple[int, int]] = []
    for start, end in zip(starts, starts[1:]):
        cmd_code = code[start:end]
        cmd_words = cmd_code.split()
        is_def_continuation = bool(cmd_words) and (
            cmd_words[0] in _DEF_CONTINUATIONS or cmd_code.startswith("|")
        )
        if is_def_continuation and spans:
            prev_start, _ = spans[-1]
            prev_words = code[prev_start:start].split()
            if prev_words and prev_words[0] == "def":
                spans[-1] = (prev_start, end)
                continue
        spans.append((start, end))

    scopes: list[tuple[str, str]] = []
    result: dict[str, str] = {}

    for start, end in spans:
        cmd_code = code[start:end]
        cmd_src = src[start:end]
        command = cmd_code.rstrip()
        tokens = _tokenize_with_lines(command)
        if not tokens:
            continue
        first, first_line = tokens[0]

        if first == "namespace":
            if len(tokens) < 2 or not _is_scope_ident(tokens[1][0]):
                raise ValueError(f"malformed namespace command: {command!r}")
            ns_name, ns_line = tokens[1]
            if len(tokens) >= 3:
                if tokens[2][0] == "in":
                    raise ValueError(f"unsupported scoped namespace command: {command!r}")
                if tokens[2][1] == ns_line:
                    raise ValueError(f"malformed namespace command: {command!r}")
            ns_parts = _split_dotted_name(ns_name, "namespace")
            scopes.extend(("namespace", seg) for seg in ns_parts)
            continue

        if first == "section" or (
            first == "noncomputable" and len(tokens) >= 2 and tokens[1][0] == "section"
        ):
            idx = 2 if first == "noncomputable" else 1
            sec_kw_line = tokens[idx - 1][1]
            if len(tokens) == idx:
                scopes.append(("section", ""))
                continue
            cand, cand_line = tokens[idx]
            if cand == "in":
                raise ValueError(f"unsupported scoped section command: {command!r}")
            if _is_scope_ident(cand):
                if len(tokens) > idx + 1:
                    if tokens[idx + 1][0] == "in":
                        raise ValueError(f"unsupported scoped section command: {command!r}")
                    if tokens[idx + 1][1] == cand_line:
                        raise ValueError(f"malformed section command: {command!r}")
                sec_parts = _split_dotted_name(cand, "section")
                scopes.extend(("section", seg) for seg in sec_parts)
            elif cand_line == sec_kw_line:
                raise ValueError(f"malformed section command: {command!r}")
            else:
                scopes.append(("section", ""))
            continue

        if first == "mutual":
            if len(tokens) >= 2 and tokens[1][1] == first_line:
                raise ValueError(f"malformed mutual command: {command!r}")
            scopes.append(("mutual", ""))
            continue

        if first == "end":
            if len(tokens) == 1:
                if not scopes:
                    raise ValueError("unmatched end")
                scopes.pop()
                continue
            cand, cand_line = tokens[1]
            if _is_scope_ident(cand):
                if len(tokens) >= 3 and tokens[2][1] == cand_line:
                    raise ValueError(f"malformed end command: {command!r}")
                _pop_scope_name(scopes, cand)
            elif cand_line == first_line:
                raise ValueError(f"malformed end command: {command!r}")
            else:
                if not scopes:
                    raise ValueError("unmatched end")
                scopes.pop()
            continue

        if _active_namespace(scopes) == expected_namespace:
            _extract_declaration(command, cmd_src, expected_namespace, result)

    return result
