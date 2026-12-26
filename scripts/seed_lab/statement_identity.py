"""Source identities for the top-level, layout-based declarations in frozen manifests."""
from __future__ import annotations

import hashlib
import re

VERSION = "statement-identity.v0.2"
LEXEME = re.compile(r'''--|/-|(?<!\w)r(?P<hashes>#*)"|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|«[^»]*»''', re.S)
COMMENT_EDGE = re.compile(r"/-|-/")
COMMAND = re.compile(r"^(?=\S)", re.M)
DECL = re.compile(r"(theorem|def)\s+([\w.']+)")


def digest(module: str, name: str, statement: str) -> str:
    fields = (VERSION, module, name, statement)
    return hashlib.sha256("\0".join(fields).encode("utf-8")).hexdigest()


def code_mask(src: str, *, hide_literals: bool = True) -> str:
    """Preserve offsets/newlines while hiding comments and literal contents."""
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
            depth = 1
            while depth:
                edge = COMMENT_EDGE.search(src, end)
                if edge is None:
                    raise ValueError("unterminated block comment")
                depth += 1 if edge[0] == "/-" else -1
                end = edge.end()
        elif match["hashes"] is not None:
            closer = '"' + match["hashes"]
            close = src.find(closer, end)
            if close < 0:
                raise ValueError("unterminated raw string")
            end = close + len(closer)

        hidden = re.sub(r"[^\n]", " ", src[match.start():end])
        if token not in ("--", "/-"):
            # Retain token boundaries without interpreting text inside literals.
            hidden = "~" + hidden[1:-1] + "~" if hide_literals else src[match.start():end]
        parts.append(hidden)
        pos = end
    parts.append(src[pos:])
    return "".join(parts)


def declarations(src: str, module: str, *, namespace: str | None = None) -> dict[str, str]:
    """Read complete theorem signatures and Frontier definitions in the module namespace."""
    code = code_mask(src)
    if namespace is not None:
        expected_namespace = namespace
    else:
        parts = module.removesuffix(".lean").split("/")
        if parts[-1].startswith("Base120_"):
            parts[-1:] = parts[-1].split("_", 1)
        expected_namespace = ".".join(parts)
    starts = [m.start() for m in COMMAND.finditer(code)] + [len(code)]
    scopes: list[str] = []
    result = {}
    for start, end in zip(starts, starts[1:]):
        command = code[start:end].rstrip()
        words = command.split()
        if not words:
            continue
        if words[0] == "namespace":
            scopes.append(words[1])
        elif words[0] == "section" or words[:2] == ["noncomputable", "section"]:
            scopes.append("")
        elif words[0] == "end" and scopes:
            scopes.pop()
        elif ".".join(filter(None, scopes)) == expected_namespace and (match := DECL.match(command)):
            kind, name = match.groups()
            if kind == "theorem":
                # Default arguments can contain assignments inside binders.
                # Depth-0 let/have bindings consume exactly the next depth-0
                # ":=" — without this, a statement like "let ssAfter := f x"
                # truncates extraction mid-signature and leaves the conclusion
                # outside the frozen text (issue #102).
                depth = 0
                binding = 0
                scan = re.compile(
                    r":=|(?<![\w.'])let(?![\w.'])|(?<![\w.'])have(?![\w.'])|[([{⦃⟨)\]}⦄⟩]"
                )
                for marker in scan.finditer(command):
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
                continue
            if name in result:
                raise ValueError(f"duplicate declaration {expected_namespace}.{name}")
            result[name] = src[start:start + len(command)]
    return result
