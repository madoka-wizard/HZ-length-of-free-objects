"""Check this project offline using a compatible existing Lean/mathlib cache.

Only the imported dependency closure is mirrored. Third-party sources and cache
files are read-only inputs. All new compiler output is inside this workspace.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def strip_comments(text: str) -> str:
    """Remove nested Lean block comments and line comments, preserving newlines."""
    result: list[str] = []
    depth = 0
    index = 0
    in_string = False
    while index < len(text):
        pair = text[index:index + 2]
        char = text[index]
        if depth:
            if pair == "/-":
                depth += 1
                index += 2
            elif pair == "-/":
                depth -= 1
                index += 2
            else:
                result.append("\n" if char == "\n" else " ")
                index += 1
        elif in_string:
            result.append(" ")
            if char == "\\":
                index += 2
            else:
                if char == '"':
                    in_string = False
                index += 1
        elif pair == "/-":
            depth = 1
            index += 2
        elif pair == "--":
            newline = text.find("\n", index)
            index = len(text) if newline == -1 else newline
        else:
            in_string = char == '"'
            result.append(" " if in_string else char)
            index += 1
    return "".join(result)


def imports(source: Path) -> list[str]:
    text = strip_comments(source.read_text(encoding="utf-8-sig"))
    result = []
    for match in re.finditer(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", text):
        result.extend(token for token in match.group(1).split() if token != "all")
    return result


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="Module names or project .lean paths")
    parser.add_argument("--cache-root", type=Path, required=True,
                        help="Existing project with .lake/packages and optional .tools/elan")
    parser.add_argument("--lean", type=Path, help="Lean executable matching this project's lean-toolchain")
    parser.add_argument("--artifact-cache-root", type=Path,
                        help="Optional project with identical pinned packages and checked artifacts; "
                             "local artifacts are reused only when their entire source closure matches")
    parser.add_argument("--force", action="store_true", help="Recheck all selected project modules")
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    root = Path(__file__).resolve().parents[1]
    cache_root = args.cache_root.resolve()
    package_root = cache_root / ".lake/packages"
    if not package_root.is_dir():
        raise RuntimeError(f"Dependency cache directory not found: {package_root}")
    toolchain_file = root / "lean-toolchain"
    toolchain = (toolchain_file if toolchain_file.exists() else cache_root / "lean-toolchain").read_text().strip()
    toolchain_name = toolchain.replace("/", "--").replace(":", "---")
    executable = "lean.exe" if os.name == "nt" else "lean"
    lean = args.lean or cache_root / ".tools/elan/toolchains" / toolchain_name / "bin" / executable
    if not lean.exists():
        found = shutil.which("lean")
        if not found:
            raise RuntimeError("Lean executable unavailable. Supply --lean.")
        lean = Path(found)
    lean = lean.resolve()
    version = subprocess.run([str(lean), "--version"], capture_output=True, text=True, check=True).stdout.strip()
    expected_version = toolchain.rsplit(":v", 1)[-1]
    if f"version {expected_version}," not in version:
        raise RuntimeError(f"Toolchain mismatch. Expected {toolchain}, found {version}")
    lean_lib = Path(subprocess.run([str(lean), "--print-libdir"], capture_output=True,
                                   text=True, check=True).stdout.strip())
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    artifact_cache = args.artifact_cache_root.resolve() if args.artifact_cache_root else None
    if artifact_cache:
        cached_manifest = json.loads((artifact_cache / "lake-manifest.json").read_text(encoding="utf-8-sig"))
        revisions = lambda m: {p["name"]: p["rev"] for p in m["packages"]}
        if revisions(cached_manifest) != revisions(manifest):
            raise RuntimeError("Artifact cache has different pinned package revisions")
        if (artifact_cache / "lean-toolchain").read_text().strip() != toolchain:
            raise RuntimeError("Artifact cache has a different Lean toolchain")
    packages = [package_root / entry["name"] for entry in manifest["packages"]]
    for package, entry in zip(packages, manifest["packages"], strict=True):
        revision = subprocess.run(
            ["git", "-c", f"safe.directory={package.as_posix()}", "-C", str(package), "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        if revision != entry["rev"]:
            raise RuntimeError(f"Cache revision mismatch for {entry['name']}. Expected {entry['rev']}, found {revision}")
    output = root / ".lake/build/lib/lean"
    output.mkdir(parents=True, exist_ok=True)
    environment = os.environ.copy()
    environment["LEAN_PATH"] = str(output)
    visited: dict[str, int] = {}
    active: set[str] = set()
    cache_compatible: dict[str, bool] = {}
    artifacts = (".olean", ".olean.private", ".olean.server", ".ir")
    mirrored = 0
    compiled = 0

    def module_path(module: str) -> Path:
        return Path(*module.split("."))

    def find_source(module: str) -> tuple[Path, Path, bool]:
        relative = module_path(module).with_suffix(".lean")
        local = root / relative
        if local.is_file():
            return local, root, True
        for package in packages:
            source = package / relative
            if source.is_file():
                return source, package, False
        raise RuntimeError(f"No source found for imported module {module}")

    def mirror(source: Path, destination: Path) -> None:
        nonlocal mirrored
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            existing = destination.stat()
            original = source.stat()
            if existing.st_size == original.st_size and existing.st_mtime_ns == original.st_mtime_ns:
                return
        temporary = destination.with_name(f".{destination.name}.{os.getpid()}.tmp")
        try:
            try:
                os.link(source, temporary)
            except OSError:
                shutil.copy2(source, temporary)
            temporary.replace(destination)
        finally:
            temporary.unlink(missing_ok=True)
        mirrored += 1

    def build(module: str) -> int:
        nonlocal compiled
        if module in visited:
            return visited[module]
        relative = module_path(module)
        # Lean's own library is resolved by the executable without LEAN_PATH entries.
        if (lean_lib / relative.with_suffix(".olean")).is_file():
            visited[module] = 0
            cache_compatible[module] = True
            return 0
        if module in active:
            raise RuntimeError(f"Cyclic import involving {module}")
        active.add(module)
        source, source_root, local = find_source(module)
        dependencies = imports(source)
        dependency_mtime = max((build(dependency) for dependency in dependencies), default=0)
        original_source = artifact_cache / relative.with_suffix(".lean") if artifact_cache else None
        cache_compatible[module] = not local or bool(
            original_source and original_source.is_file()
            and original_source.read_bytes() == source.read_bytes()
            and all(cache_compatible[dependency] for dependency in dependencies)
        )
        target = output / relative.with_suffix(".olean")
        cached = source_root / ".lake/build/lib/lean" / relative.with_suffix(".olean")
        if artifact_cache and cache_compatible[module] and (not local or not args.force):
            alternate = artifact_cache / ".lake/build/lib/lean" / relative.with_suffix(".olean")
            if alternate.is_file():
                cached = alternate
        if cached.is_file() and (not local or
                (artifact_cache and cache_compatible[module] and not args.force)):
            for suffix in artifacts:
                companion = cached.with_suffix(suffix)
                if companion.is_file():
                    mirror(companion, output / relative.with_suffix(suffix))
        elif (not local or not args.force) and target.is_file() and target.stat().st_mtime_ns >= max(
                dependency_mtime, source.stat().st_mtime_ns):
            pass
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            print(f"Checking {module}", flush=True)
            # Compile into a new file so a mirrored hardlink can never be modified in place.
            with tempfile.TemporaryDirectory(dir=target.parent) as staging:
                staged = Path(staging) / target.name
                options = []
                if not local and source_root.name == "mathlib":
                    options = ["-DautoImplicit=false", "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true"]
                result = subprocess.run(
                    [str(lean), "-j1", *options, "-R", str(source_root), "-o", str(staged), str(source)],
                    cwd=root, env=environment,
                )
                if result.returncode:
                    raise RuntimeError(f"Lean check failed for {module}")
                for suffix in artifacts:
                    companion = staged.with_suffix(suffix)
                    destination = target.with_suffix(suffix)
                    if companion.exists():
                        companion.replace(destination)
                    else:
                        destination.unlink(missing_ok=True)
            compiled += 1
        active.remove(module)
        visited[module] = target.stat().st_mtime_ns
        return visited[module]

    modules = args.modules or ["WreathLength", "AxiomAudit"]
    for entry in modules:
        module = entry
        if entry.endswith(".lean"):
            path = Path(entry)
            if path.is_absolute():
                path = path.relative_to(root)
            module = ".".join(path.with_suffix("").parts)
        build(module)
    print(f"Lean checks passed. {len(visited)} modules visited, {mirrored} cache files mirrored, {compiled} modules compiled.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (RuntimeError, OSError, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)
