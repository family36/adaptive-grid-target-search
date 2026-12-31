# Rebuild the preprint and check the proofs

Use a clean archive of version 1.0.0 with the dotfiles included. If you
have a Git checkout, use `git archive` on the intended commit and extract
it into a new directory. Run the following commands in order from its
root in a Linux shell. Use Python 3.11 or later with the standard library.
Keep all output in unused sibling directories. Avoid spaces in the paths.
The Windows environment in the [paper notes](paper/REPRODUCE.md)
describes the original PDF build. The Linux commands below rebuild
that PDF and check it byte for byte before compiling the Lean proofs.

## Check the input files

```sh
sha256sum SHA256SUMS
python3 -IB verify.py
```

Record the first digest separately. The [verifier](verify.py) checks
the contents of every other file against [SHA256SUMS](SHA256SUMS).
It rejects missing, duplicate, changed or extra files, Git metadata
and symbolic links. Verify the provenance of the archive separately.

## Rebuild the paper

Use TeX Live 2026 with pdfTeX 1.40.29, BibTeX 0.99e, Latin Modern,
microtype, geometry, AMS, hyperref, PGF/TikZ and the plain bibliography
style. See the [typesetting notes](paper/REPRODUCE.md) for details.

```sh
python3 -IB paper/constants.py
python3 -IB paper/build.py ../paper-build --compare
```

The first script checks scalar inequalities from the paper with exact
arithmetic. The second typesets the six inputs with shell escape disabled.
It checks for unresolved references and typesetting diagnostics and
compares the result with the [included PDF](paper/main.pdf). Expect
`"diagnostics": []` and `"identical": true` in `../paper-build/build.json`.
If a different TeX installation produces different bytes, retain its logs
and inspect the rendered pages before drawing any conclusions.

## Prepare the Lean toolchain

Keep the paths free of colons as well as spaces. Install the full [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
for your platform. Put its own `bin` directory first on `PATH`, ahead
of any Elan shims. Include Lake, the C toolchain and `leantar`.
If you already have the release on your path, check it with `lean --githash`.
Otherwise, with Elan, you can select the binaries as follows.

```sh
elan toolchain install leanprover/lean4:v4.36.0
prefix="$(elan run leanprover/lean4:v4.36.0 lean --print-prefix)"
export PATH="$prefix/bin:$PATH"
lean --githash
```

The expected commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
You also need Python 3.11 or later with its standard library, Git,
a recent curl with parallel transfers, several GB of free disk space
and HTTPS access to GitHub and `cache.mathlib.org` for the download.

## Fetch the public dependencies

```sh
python3 -IB lean/fetch.py ../deps
python3 -IB lean/fetch.py --verify ../deps
```

The [fetcher](lean/fetch.py) checks out the nine revisions in
[dependencies.json](lean/dependencies.json), including
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
It checks these pins against the [Lake manifest](lean/lake-manifest.upstream.json)
and Mathlib's own dependencies. It compares each checkout's HEAD and
all files outside the top-level `.git` and `.lake` directories with the
corresponding Git tree. Git checks use raw bytes. Each checkout uses
`core.symlinks=false` to preserve link targets as plain files. The
separate license, configuration and Mathlib manifest hashes use CRLF,
reproduced in memory for those checks only.

Lake builds Mathlib's cache client. The client downloads the dependencies
of the 42 direct Mathlib imports from the official master cache. The
fetcher tests these imports in Lean and saves a SHA-256 inventory of
the downloaded library trees. This procedure trusts the Lean release,
the upstream build code and the public precompiled libraries. The
inventory checks for later changes. It cannot establish the origin
of the binaries or detect replacement of both the files and the inventory.

Keep the entire `../deps` directory, including `libraries.json`. The
second command runs offline. Avoid running Lake in this directory,
as the fetcher moves the packages after unpacking the cache. After a
failed download, resolve the reported error and choose a new directory.

## Build and inspect the proofs

```sh
python3 -IB lean/build.py ../deps/packages ../lean-build
```

This step runs offline. The [builder](lean/build.py) checks the package
sources and library inventory before and after compiling. It checks
the inputs against [reference.json](lean/reference.json), verifies
Lean's version, commit and installation path, and sets its own import
paths. Use `--jobs 1` to reduce peak memory use. The default is two
concurrent local compiler processes. Each uses `-j2`. The separator
modules compile one at a time with `-j4`. The environment sets
`LEAN_NUM_THREADS=2`.

1. The builder checks the [source list](lean/pool/sources.json)
   and compiles the 14 modules needed by the planar separator from
   [Lean Pool](https://github.com/LeanPool/lean-pool/tree/51313807534a39e058e6267ea2468b0e1b226f95).
   The excerpts preserve the [license](lean/pool/src/LICENSE) and
   [notice](lean/pool/src/NOTICE). The remaining Pool modules and
   the Pool-only package TauCeti are unnecessary. The builder compares
   the complete output of [CheckSeparator.lean](lean/pool/CheckSeparator.lean)
   with its reference hash and checks three axiom reports.
2. It compiles all 51 local modules reachable from [Check.lean](lean/Check.lean),
   including the check itself. The import path contains the new local
   and separator outputs and eight verified dependency libraries.
   The ninth package, Cli, is pinned and unused. For each source, the
   builder compares Lean's ordered `--deps` output with the expected
   direct imports and their actual file locations.
3. It checks the six printed definitions and 110 type and axiom pairs
   against the original declaration output. Only `propext`,
   `Classical.choice` and `Quot.sound` are allowed. The two main
   declarations in [Cutoff.lean](lean/Cutoff.lean) must have types
   `Cutoff.CutoffClaim` and `Cutoff.MClaim`. The check also applies
   them to the expanded statements. Read [CutSpec.lean](lean/CutSpec.lean)
   and the [proof map](PROOF-MAP.md) for the assumptions on records
   and information at each draw.

Require a zero exit status and the final `PASS` line. Inspect
`../lean-build/build.log` for commands, search paths, diagnostics and
exit codes. Two linter warnings in `CutSpec.lean` concern implicit use
of the measurable space named `m`. The original specification keeps
these bindings.

The file `../lean-build/declarations.txt` contains the reported text
in order. Its SHA-256 covers each line marker `-- Check.lean:<line>`,
a newline, the displayed value and a newline, encoded in UTF-8 with
LF. The separator hash covers its full text output with LF.
`../lean-build/olean.json` lists the SHA-256 values of 108 object files
checked for changes during the build. These comprise the 65 new files,
42 direct Mathlib imports and Lean's `Init`. The reference hash for the
object list covers the sorted library-relative keys joined with LF and
no final newline. This checks the names and origins across platforms.
For a byte comparison on the same platform, repeat the build with a
new output path and compare both `olean.json` files and both
`declarations.txt` files.

## Confirm the archive is unchanged

```sh
python3 -IB verify.py
sha256sum SHA256SUMS
```

Require the same digest as at the start. Keep the output directories
and terminal transcript separately from the archive.

## Source credits

[An N^(5/3) lower bound for online Snake, v1.0.0](https://github.com/family36/online-snake-lower-bound/tree/b439aab054d00a1b595eab058bf28dcc2ff855a9)
by Keita Yamamoto supplies the MIT-licensed file checker, the upstream
Lake manifest and the basis of the dependency fetcher. The latter now
requires a fresh directory and requests 42 Mathlib imports.
In [lean/R0067](lean/R0067), the following files come from that release.

- Unchanged modules are Graph, GraphWalk, Plane, PlaneBase, PlaneDarts,
  PlaneEuler, PlaneFlow, PlaneLattice, PlaneRotation, Spec, SwitchWalk
  and TraceSlices. Only the grid definitions from the game model are
  needed here. Its game statements are outside the two claims checked here.
- Arcs, ArcsBase, ArcsMerge, ArcsPos, Partition, Sides, SidesCoordinates,
  SidesOrder, SidesWalk, Trace and TracePath accommodate a variable partition
  scale. Crossings, GraphApply and Segment retain the path and graph
  arguments needed here, without the earlier game reduction.

The module ActualPlane connects the geometry to this proof.
The separator source files and their original headers are unchanged.
See [LICENSE](LICENSE) for rights and terms.
