# Development

## Standard checks

```sh
lake exe cache get
lake build
python scripts/check_project.py
```

The default Lake targets are the public library and the axiom audit. The latter
fails if a principal result uses any axiom other than the three standard Lean
foundational axioms. `check_project.py` checks the local import closure, rejects
proof placeholders, and checks that project Markdown files are English.

## Focused checks

```sh
lake env lean HZFormalization/FreeToWreath/Induction.lean
lake env lean WreathLength/MainResults.lean
lake env lean AxiomAudit.lean
```

Compile changed dependencies before checking a dependent file directly.

## Offline checking

An existing compatible project can supply the pinned packages and toolchain:

```sh
python scripts/check.py --cache-root /path/to/compatible-project
```

A second, compatible source project can also supply compiled artifacts:

```sh
python scripts/check.py --cache-root /path/to/compatible-project \
  --artifact-cache-root /path/to/checked-project
```

The checker verifies the package revisions and Lean version. A local artifact is
reused only when its source and transitive local source dependencies match. New
compiler output is written inside this project; input caches are read-only.
Use `--force` to recompile the selected local source closure.

## Local article

`paper/` is deliberately ignored. It contains the supplied PDF, the new TeX
article, generated local source views, and the compiled PDF. Its build script
checks that every numbered statement has a badge and that every badge resolves
to an existing Lean declaration. Set its GitHub base URL only after publication.

```sh
python paper/build.py
```

This requires `latexmk` and TeX Live. The output is
`paper/output/pdf/hz-length-wreath.pdf`.
