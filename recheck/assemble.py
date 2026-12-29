#!/usr/bin/env python3
"""Assemble a multi-module Lyren proof unit into a single text for //compiler:export.

    assemble.py LYREN_ROOT FILE.lyr

Reads FILE.lyr and recursively resolves `let env.<path>` imports (from
`<LYREN_ROOT>/lyren/std/...` for `env.std.*` and sibling `.lyr` files beside the
importing file for local modules, ignoring built-in `env.core.*` / `env.s0.*`).
Outputs the topological closure with `let env.module := env.<path>` headers closing
each imported module, matching the joined unit format read by Lyren's `modules.lyr`.
"""
import os
import re
import sys

BUILTIN_PREFIXES = ("core", "s0")

# Match `let` optional `{...}` `env.` followed by a path or parenthesized tree.
IMPORT_START = re.compile(
    r"^\s*let\s+(?:\{[^}]*\}\s+)?env\.",
    re.MULTILINE,
)


def strip_comments(text: str) -> str:
    out = []
    for line in text.splitlines():
        idx = line.find("//")
        out.append(line[:idx] if idx >= 0 else line)
    return "\n".join(out)


def parse_group(s: str, pos: int, prefix: list[str]) -> tuple[list[list[str]], int]:
    """Parse comma-separated import items inside `(...)`."""
    results: list[list[str]] = []
    n = len(s)
    while pos < n:
        while pos < n and s[pos] in " \t\r\n,":
            pos += 1
        if pos >= n or s[pos] == ")":
            return results, pos + 1
        m = re.match(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", s[pos:])
        if not m:
            break
        parts = m.group(0).split(".")
        pos += m.end()
        cur = prefix + parts
        if pos < n and s[pos] == "." and pos + 1 < n and s[pos + 1] == "(":
            sub, pos = parse_group(s, pos + 2, cur)
            results.extend(sub)
        else:
            results.append(cur)
    return results, pos


def extract_import_paths(text: str) -> list[list[str]]:
    """Return full dotted paths referenced by `let env...` directives."""
    clean = strip_comments(text)
    paths: list[list[str]] = []
    pos = 0
    n = len(clean)
    while True:
        m = IMPORT_START.search(clean, pos)
        if not m:
            break
        i = m.end()
        # Skip `let env.module := ...`, `let env.package := ...`, `let env.memory := ...`
        rest = clean[i:]
        if re.match(r"(?:module|package|memory)\s*:=", rest):
            pos = i
            continue
        if i < n and clean[i] == "(":
            sub, end = parse_group(clean, i + 1, [])
            paths.extend(sub)
            pos = end
        else:
            pm = re.match(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", rest)
            if not pm:
                pos = i
                continue
            parts = pm.group(0).split(".")
            j = i + pm.end()
            if j < n and clean[j] == "." and j + 1 < n and clean[j + 1] == "(":
                sub, end = parse_group(clean, j + 2, parts)
                paths.extend(sub)
                pos = end
            else:
                paths.append(parts)
                pos = j
    return paths


def resolve_module(lyren_root: str, current_file: str, parts: list[str]) -> tuple[str, str] | None:
    """Resolve an import path (either whole module or module.member) to (module_name, file_path)."""
    if not parts or parts[0] in BUILTIN_PREFIXES:
        return None

    # Candidate prefixes: either the full path names a module, or all-but-last names a module.
    candidates = [parts]
    if len(parts) >= 2:
        candidates.append(parts[:-1])

    for cand in candidates:
        if cand[0] == "std" and len(cand) >= 2:
            rel = os.path.join(*cand[1:]) + ".lyr"
            fp = os.path.join(lyren_root, "lyren", "std", rel)
            if os.path.isfile(fp):
                return ".".join(cand), os.path.abspath(fp)
        else:
            # Sibling file relative to importing file's directory
            base_dir = os.path.dirname(os.path.abspath(current_file))
            rel = os.path.join(*cand) + ".lyr"
            fp = os.path.join(base_dir, rel)
            if os.path.isfile(fp):
                return ".".join(cand), os.path.abspath(fp)
    return None


def assemble(lyren_root: str, root_file: str) -> str:
    root_abs = os.path.abspath(root_file)
    visited: set[str] = set()
    order: list[tuple[str | None, str]] = []

    def dfs(fp: str, mod_name: str | None) -> None:
        if fp in visited:
            return
        visited.add(fp)
        with open(fp, "r", encoding="utf-8") as f:
            text = f.read()
        for parts in extract_import_paths(text):
            resolved = resolve_module(lyren_root, fp, parts)
            if resolved is None:
                continue
            dep_mod, dep_fp = resolved
            if dep_fp != root_abs:
                dfs(dep_fp, dep_mod)
        order.append((mod_name, fp))

    dfs(root_abs, None)

    chunks: list[str] = []
    for mod_name, fp in order:
        with open(fp, "r", encoding="utf-8") as f:
            body = f.read()
        if body and not body.endswith("\n"):
            body += "\n"
        chunks.append(body)
        if mod_name is not None:
            chunks.append(f"\nlet env.module := env.{mod_name}\n\n")
    return "".join(chunks)


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit("usage: assemble.py LYREN_ROOT FILE.lyr")
    sys.stdout.write(assemble(sys.argv[1], sys.argv[2]))


if __name__ == "__main__":
    main()
