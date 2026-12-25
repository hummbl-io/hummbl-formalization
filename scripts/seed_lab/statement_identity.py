"""Source identities for the top-level, layout-based declarations in frozen manifests."""
from __future__ import annotations

import hashlib
import re

VERSION = "statement-identity.v0.2"
LEXEME = re.compile(
    r'''--|/-|(?<!\w)r(?P<hashes>#*)"|"(?:\\.|[^"\\])*"|(?<![\w'])'(?:\\.|[^'\\\n])'|«[^»]*»|`\(''',
    re.S,
)
_QUOT_SCAN = re.compile(
    r'''--|/-|(?<!\w)r(?P<hashes>#*)"|"(?:\\.|[^"\\])*"|(?<![\w'])'(?:\\.|[^'\\\n])'|«[^»]*»|[()]''',
    re.S,
)
COMMENT_EDGE = re.compile(r"/-|-/")
COMMAND = re.compile(r"^(?=\S)", re.M)
DECL = re.compile(r"(theorem|def)\s+([\w.']+)")
_BINDING_SCAN = re.compile(
    r":=|(?<![\w.'])let(?![\w.'])|(?<![\w.'])have(?![\w.'])|[([{⦃⟨)\]}⦄⟩]"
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
        elif token == "`(":
            end = _scan_quotation_end(src, end)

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


def declarations(src: str, module: str) -> dict[str, str]:
    """Read complete theorem signatures and Frontier definitions in the module namespace."""
    code = code_mask(src)
    parts = module.removesuffix(".lean").split("/")
    if parts[-1].startswith("Base120_"):
        parts[-1:] = parts[-1].split("_", 1)
    expected_namespace = ".".join(parts)
    starts = [m.start() for m in COMMAND.finditer(code)] + [len(code)]

    # Merge column-0 `where` continuation blocks into the preceding command so
    # auxiliary definitions attached to a `def Frontier.*` remain inside its
    # frozen body (theorem signatures still terminate at their proof-boundary :=).
    spans: list[tuple[int, int]] = []
    for start, end in zip(starts, starts[1:]):
        cmd_words = code[start:end].split()
        if cmd_words and cmd_words[0] == "where" and spans:
            prev_start, _ = spans[-1]
            spans[-1] = (prev_start, end)
        else:
            spans.append((start, end))

    scopes: list[tuple[str, str]] = []
    result: dict[str, str] = {}

    for start, end in spans:
        cmd_code = code[start:end]
        cmd_src = src[start:end]
        command = cmd_code.rstrip()
        words = command.split()
        if not words:
            continue
        header_words = command.splitlines()[0].split()

        if header_words[0] == "namespace":
            if len(header_words) != 2 or header_words[1] == "in":
                raise ValueError(f"malformed namespace command: {command!r}")
            ns_parts = _split_dotted_name(header_words[1], "namespace")
            scopes.extend(("namespace", seg) for seg in ns_parts)
            continue

        if header_words[0] == "section" or header_words[:2] == ["noncomputable", "section"]:
            idx = 2 if header_words[0] == "noncomputable" else 1
            rest = header_words[idx:]
            if len(rest) > 1 or (rest and rest[0] == "in"):
                raise ValueError(f"malformed section command: {command!r}")
            sec_name = rest[0] if rest else ""
            scopes.append(("section", sec_name))
            continue

        if header_words[0] == "mutual":
            scopes.append(("mutual", ""))
            continue

        if header_words[0] == "end":
            if len(header_words) == 1:
                if not scopes:
                    raise ValueError("unmatched end")
                scopes.pop()
            elif len(header_words) == 2:
                _pop_scope_name(scopes, header_words[1])
            else:
                raise ValueError(f"malformed end command: {command!r}")
            continue

        if _active_namespace(scopes) == expected_namespace:
            _extract_declaration(command, cmd_src, expected_namespace, result)

    return result
