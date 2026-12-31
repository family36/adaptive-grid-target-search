# Short completions in adaptive target search on a grid

[Preprint v1.0.0](main.pdf) by Keita Yamamoto has not undergone peer review. Sections 1–6 contain the complete argument and the game application. Appendix A gives a second proof for process M. It can be omitted without changing the proofs in Sections 1–6.

The [proof map](../PROOF-MAP.md) identifies the Lean proofs of Theorem 1, Corollary 2 and their supporting results. The alternating-row example in Section 2, the game application in Section 6 and Appendix A are outside the formalization. See the [full reproduction instructions](../REPRODUCE.md) for the Lean checks.

## Rebuild

Use Python 3.11 or later and a TeX installation providing pdfLaTeX, BibTeX, Latin Modern, microtype, AMS, geometry, hyperref and PGF/TikZ. The reference system used Python 3.13.15, pdfTeX 1.40.29 and BibTeX 0.99e from TeX Live 2026 on Windows 11. No project files outside this directory, network access or shell escape are needed. From this directory run

```text
python -B constants.py
python -B build.py ../../fresh --compare
```

Choose a new or empty output directory outside the distribution for each run. The example uses `../../fresh`. The first command checks selected scalar inequalities with exact arithmetic. It cannot verify the proofs. The second copies the six typesetting inputs, runs pdfLaTeX, BibTeX and pdfLaTeX twice more, checks the last log and bibliography, then compares the PDF bytes. The output directory contains `main.pdf`, `main.bbl`, the four transcripts and a `build.json` record of commands, versions and SHA-256 digests. First-pass references are resolved by the later passes. The script fixes the build epoch and the source suppresses variable PDF timestamps and trailer identifiers.

Other TeX releases may produce different bytes. Without `--compare` the same build checks the logs and reports the new digest. Check the layout, links, references and formulas separately after changing the typesetting environment.

## Files

- [main.tex](main.tex) sets the typography and contains the abstract, introduction, scope of formal verification and AI disclosure.
- [body.tex](body.tex) contains the model, short-completion theorem, proof and stopped dichotomy.
- [entrances.tex](entrances.tex) is the original vector source for Figure 1.
- [game.tex](game.tex) proves the application to online Snake.
- [supplement.tex](supplement.tex) contains the alternative argument.
- [references.bib](references.bib) contains the bibliography.
- [build.py](build.py) and [constants.py](constants.py) use only the Python standard library.

The [online Snake preprint](https://github.com/family36/online-snake-lower-bound/releases/tag/v1.0.0) is used for comparison and attribution. It is not needed for any step of either proof. The planar separator results used in the two proofs are stated where applied.
