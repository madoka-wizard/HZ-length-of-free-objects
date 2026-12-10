"""Check the local source closure and repository hygiene."""
from __future__ import annotations

from pathlib import Path
import re

from check import imports, strip_comments


ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {".git", ".lake", ".tools", "tmp", "paper", "__pycache__"}


def project_files(pattern: str):
    for path in ROOT.rglob(pattern):
        if not any(part in EXCLUDED for part in path.relative_to(ROOT).parts):
            yield path


def main() -> None:
    sources = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts): path
        for path in project_files("*.lean")
    }
    graph: dict[str, list[str]] = {}
    for name, path in sources.items():
        text = path.read_text(encoding="utf-8-sig")
        if re.search(r"\b(?:sorry|admit|axiom)\b", strip_comments(text)):
            raise SystemExit(f"Proof placeholder or additional axiom: {path.relative_to(ROOT)}")
        dependencies = imports(path)
        for dependency in dependencies:
            if dependency.startswith(("HZFormalization.", "WreathLength.")) and dependency not in sources:
                raise SystemExit(f"Missing local import {dependency} in {name}")
        graph[name] = [dependency for dependency in dependencies if dependency in sources]

    visited: set[str] = set()

    def visit(name: str) -> None:
        if name in visited:
            return
        visited.add(name)
        for dependency in graph[name]:
            visit(dependency)

    for name in ("WreathLength", "AxiomAudit"):
        visit(name)
    unused = sorted(sources.keys() - visited)
    if unused:
        raise SystemExit("Unused local modules: " + ", ".join(unused))
    markdown = list(project_files("*.md"))
    for path in markdown:
        if re.search(r"[\u0400-\u052f]", path.read_text(encoding="utf-8-sig")):
            raise SystemExit(f"Non-English project Markdown: {path.relative_to(ROOT)}")
    print(f"Project checks passed: {len(sources)} Lean modules, {len(markdown)} Markdown files.")


if __name__ == "__main__":
    main()
