# Short completions in adaptive target search on a grid

**Keita Yamamoto** · Preprint v1.0.0 · Not peer reviewed

[Read the paper](paper/main.pdf) · [Version DOI 10.5281/zenodo.25843795](https://doi.org/10.5281/zenodo.25843795) · [LaTeX source](paper/main.tex) · [Lean proofs](lean/Cutoff.lean)

## In plain words

Imagine tracing a route on squared paper. You cannot revisit a square.
Each time you reach a destination, someone picks a large set of unused
squares and draws your next destination uniformly from it. The set can
depend on your entire route. You can even abandon a trip when you
dislike the draw.

If you keep only trips that finish, every one of them might look fast.
How often can you finish **and** be fast? We show that the chance falls
exponentially in the number of destinations. The proof uses a planar
separator to describe a short route by two short lists of color changes,
one on the board and one in time.

## Results

Let $N=n^2$ with $n$ even and $n\ge 2^{64}$. Fix $0<\delta\le 1/2$ and
an integer $2^{56}\le K\le (2^{49}n)^{1/(1+\delta)}$.
There can be up to $N/8$ fixed obstacles. Each draw is uniform given
all information just before it, on a chosen set of at least $N/4$
unused, unobstructed vertices. Put $L=2^{-52}nK^{1+\delta}$.

- **Theorem 1.** Given the initial information, the probability of
  reaching all $K$ targets in fewer than $L$ steps is at most
  $2^{1-15K/16}$ almost surely. A search can stop before or after a
  draw or during a walk. A hit on the cutoff step counts.
- **Corollary 2.** Suppose the search stops early only when the next
  draw is unreachable. Either the chance of stopping early is at least
  $1/4$, or the chance that the last arrival takes at least $L$ steps
  from the start is at least $1/4$. Section 5 specifies this reading
  of [Leonard's Conjecture 5.6](https://github.com/milanleonard/subquadratic-online-snake/blob/2f691448d72dab0733fea89d507919fe8fa942b0/paper/main.tex#L325-L331).
- **Theorem 3.** For online Snake under the rules of §6, a randomized
  strategy that plays legally and fills the board almost surely needs
  at least $2^{-60}N^{5/3}$ moves in expectation. This allows reversal
  into a departing tail at length two. The exponent also occurs in
  [the earlier online Snake preprint](https://github.com/family36/online-snake-lower-bound/releases/tag/v1.0.0)
  under different hypotheses. Section 1 compares the constants and rules.

## Verification

The paper gives self-contained arguments for the search bound and its
applications, with the planar separator theorems stated where used.
[Lean 4.36.0](lean/lean-toolchain) checks Theorem 1 and Corollary 2.
The [proof map](PROOF-MAP.md) explains what an application must supply,
including valid records and the full information before each draw.
The example in §2, the game argument in §6 and the second proof in
Appendix A are hand arguments. [Python checks](paper/constants.py)
cover selected numerical inequalities.

## AI use

OpenAI Codex agents contributed to the mathematical arguments, writing,
figure, literature comparisons, Lean proofs and checks. AI reviews are
technical checks. They do not constitute journal peer review. The author
has not individually verified every proof step or calculation.

## Files and citation

Follow [REPRODUCE.md](REPRODUCE.md) to check the [file list](SHA256SUMS),
rebuild the PDF and compile the proofs. The [v1.0.0 release](https://github.com/family36/adaptive-grid-target-search/releases/tag/v1.0.0)
includes the PDF and source archives.

**Suggested citation**

Keita Yamamoto (2026). *Short completions in adaptive target search on a grid*
(Version 1.0.0) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25843795](https://doi.org/10.5281/zenodo.25843795)

See [CITATION.cff](CITATION.cff) for the citation metadata.
The [license](LICENSE) covers the paper and documentation under CC BY 4.0 and original code
and proofs under MIT. The included Lean Pool sources retain their
[Apache 2.0 license](lean/pool/src/LICENSE) and [notice](lean/pool/src/NOTICE).
