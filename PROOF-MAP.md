# From the paper to the Lean proofs

The two results in [Cutoff.lean](lean/Cutoff.lean) concern the search in
[§§2–5 of the paper](paper/main.pdf). [Check.lean](lean/Check.lean) checks
their expanded statements. Names below are in `Cutoff` unless otherwise indicated.

| Result | Lean declaration | Conclusion |
| --- | --- | --- |
| Theorem 1, §2 (1)–(3) | `Cutoff.cutoff` proves `CutoffClaim` | Even with voluntary stops, $\Pr(\sigma=K,\ \tau_K<L\mid\mathcal I)\le 2^{1-15K/16}\le 1/2$ almost surely. |
| Corollary 2, §5 (17)–(19) | `Cutoff.corollaryM` proves `MClaim` | Under M, $\Pr(\sigma<K)\ge 1/4$ or $\Pr(\tau_\sigma\ge L)\ge 1/4$. |

## Applying the results

[`Params`](lean/CutParams.lean) requires positive even $n$, $N=n^2\ge 2^{128}$,
real $0<\delta\le 1/2$ and integer $2^{56}\le K\le(2^{49}n)^{1/(1+\delta)}$.
The threshold `limit` is $L=c_3nK^{1+\delta}$ with $c_3=2^{-52}$. The upper
endpoint in (18) agrees because $N/(8c_3\sqrt N)=2^{49}n$.
The statements retain Leonard's even board size and obstacle budget.
The probability estimate in §4.2 uses the lower bound on the size of
the actual draw set, even if the obstacle budget has slack.

To apply either result to a strategy, you must supply a probability space
and a [`Process`](lean/CutSpec.lean), identify the full information available
immediately before each draw and prove `Valid` for those records. Lean takes
this correspondence as input. In particular, `Valid.randomness` checks
`disclosed k ≤ pre k`. You must show that the information you supply
accounts for all private randomness revealed by then. If the strategy
is specified only almost surely, you can first restrict the probability
space and its information sets to a measurable set of full probability
on which the records are valid.

- **Walk.** The initial information $\mathcal I$ determines the obstacles
  ($|B_0|\le N/8$) and start. Both may be random in Lean, so §5 can
  specialize to fixed obstacles. The observed walk `Q`
  avoids obstacles and repeats no vertex. [`R0067.Cell` and `R0067.Adj`](lean/R0067/Spec.lean)
  use zero-based coordinates and unit horizontal or vertical steps.
- **Draws.** `R k` is $R_{k+1}$ in §4.2. The increasing information
  `pre k` includes $\mathcal I$, disclosed randomness, the draw decision
  `R k` and the chosen set $F_k$. On drawing, past targets and walk prefixes
  must be known. The set $F_k$ contains at least $N/4$ points and lies
  in the unused, obstacle-free set $U_k$ (`freeAt k`). `Valid.uniform`
  requires, for every `pre k`-measurable $H$ inside `R k` and every fixed $D$,
  $\Pr(H\cap\lbrace a_{k+1}\in D\rbrace)=\int_H |F_k\cap D|/|F_k|\,d\Pr$.
- **Stopping.** `Process.Record` holds on every outcome. The count $\sigma$
  records arrivals. `P k` ends at arrival $k$ for $1\le k\le\sigma$,
  `P 0` contains just the start and later missing prefixes are empty.
  `lastTime` counts edges through the last arrival, even if `Q` continues
  partway to an unreached target. A hit on the cutoff step counts.
  A blocked draw ends the search immediately. Theorem 1 also allows
  abandonment before or after a draw or during the walk. No redraws occur.

## G1. Averaging over shifts · §3.1 (4)–(7)

[`sizes`](lean/CutSize.lean) takes $b=\lfloor n/\sqrt K\rfloor$ and pads
the grid to $d=\lfloor n/b\rfloor+2$ tiles per side, with $(d+1)^2+2\le16K$.
[`Size.move`](lean/CutShift.lean) adds the shift to each point, reversing
the paper's offset modulo $b$. `Size.fiber` counts only original board points,
at most $N/K$ per tile. For a walk of $\ell<L$ edges, `Size.crossings_sum`
gives $\sum_s B_s=\ell b$. Since $2^{51}L\le bK^2$, `Size.many` gives
$2^{50}B_s\le K^2$ for at least half of all $b^2$ shifts. The finite sum
requires no extra randomness on the search space.

## G2. Compression and separation · §3.2 (8)–(9)

For a simple path and a shift meeting G1 with at least one crossing,
[`R0067.Compressed.actual_plane`](lean/R0067/ActualPlane.lean) gives a plane
rotation system for the simple graph of corners, crossings and endpoints.
[`describe`](lean/CutDescribe.lean) bounds its order by $5\cdot2^{-52}K^2$
and assigns each board point to its tile's lower left corner.
[`separate`](lean/CutSep.lean) normalizes area only on pieces above $N/16$.
[`PlanarSeparator.planar_separator_induce`](lean/pool/src/LeanPool/PlanarSeparator/PlanarSeparator/Separator.lean)
gives the $6\sqrt v$ bound used in (9) for a piece of $v$ vertices.
The weighted separator theorem in §3.2 allows disconnected pieces.
In Lean, `IsPlane` includes connectivity of the ambient graph. The
induced piece being split need not itself be connected.
Each side has at most $2/3$ of the parent's area. Seven levels and at most
127 splits give 128 colors and a separator of size $z<2^{-15}K$.

## G3. The two words · §3.3 (10)–(12)

[`spatial`](lean/CutSpace.lean) marks the starting tile and tiles touching
the separator with `none` (the star). There are $e\le1+4z\le K/4096$ such
tiles and at most $2e$ spatial changes. Adding all stars to each color's
ordinary area of at most $N/16$ gives regions of size at most $N/8$.
[`temporal`](lean/CutTime.lean) keeps the entrance color throughout a stay,
using a new crossing on reentry. It charges changes on leaving separator
vertices, then takes the arrival subsequence. This gives at most $z$
changes. Exceptional arrivals accept any color, so their labels can
differ from the paper's while still giving $a_j\in D_{t_j}(w)$.

With **zero crossings**, [`describe_zero`](lean/CutZero.lean) bypasses G2.
It marks only the starting tile with color zero and uses that color for
every arrival. This costs at most two spatial changes.

## C. Counting the cover · §4.1 (13)

[`Count.candidates_card`](lean/CutCount.lean) sums weights recursively with
a factor $2^{-20}$ per change. For each fixed length up to $16K$ and an
alphabet of at most 129 symbols, at most $2^{K/32}$ words have at most
$K/1024$ changes. `families_card` bounds the resulting region sequences
by $2^{K/16}$ per shift. Where the paper discards a pair with any oversized
region, [`safe`](lean/CutWords.lean) empties just that region. Every region
used by the constructed words survives, including the starting tile in
the zero-crossing case. [`geometry`](lean/CutCover.lean) proves
[`Cover`](lean/CutCoverSpec.lean) with the families fixed before the path
and targets.

## P. Conditional probability · §4.2 (14)–(16)

[`Process.Record.complete`](lean/CutPath.lean) extracts the ordered targets
from a short completed path after its start. For a fixed region sequence,
[`Valid.hits_bound`](lean/CutDraw.lean) tests each step on an initial event
intersected with prior success and the actual draw event. The denominator
includes even blocked or abandoned draws. Each step contributes a factor
of at most $(N/8)/(N/4)=1/2$, without conditioning on completion.
[`Valid.integrated`](lean/CutMass.lean) takes the union over each family
without a time restriction. [`mass_of_many` and `combine_bound`](lean/CutMassAux.lean)
give $2\cdot2^{K/16}2^{-K}=2^{1-15K/16}$. Testing all initial events yields
the almost sure bound on the conditional expectation of the
`Process.short` indicator in [`conditional`](lean/CutConditional.lean).

## M. Stopping only on blockage · §5 (17)–(19)

In the paper's stopped reading of Leonard's Conjecture 5.6, `Process.IsM`
requires a blocked draw at every early stop. Until completion or blockage,
each stage must draw and each reachable target must be reached. `Process.CanReach` tests
reachability using the current vertex and $U_k$. A block on the first
draw gives $\sigma=\tau_\sigma=0$, and a block on the last gives $\sigma=K-1$.
The blocked target has no arrival time.

[`dichotomy`](lean/CutConditional.lean) integrates Theorem 1 and writes the
complement as $\lbrace\sigma<K\rbrace\cup\lbrace\tau_\sigma\ge L\rbrace$. Equality at $L$
belongs to the long event. The union has probability at least $1/2$,
so one event has probability at least $1/4$. This calculation allows
voluntary stops. M is needed to identify early stopping with blockage,
as in [`Process.IsM.early_eq_blocked` and `MClaim.blocked_dichotomy`](lean/CutBlocked.lean).

**Outside the formalization** are the illustrative serpentine example
in §2, the online Snake lower bound in §6 and the alternative proof in
Appendix A.

## A detail of the hand argument in §6

Fix a window and a group index $j$. Split $S_j$ by the move after
which the group starts. At each possible move, the start event $S$
is known before the next draw. Off $S$, use a search with a fixed
start, no obstacles and a voluntary stop before its first draw.
On $S$, use the group from the paper. Its initial information includes
the window history $\mathcal H$ and the decision to start. Thus Theorem 1
and the tower property give
$\Pr(E_{j+1}\cap S\mid\mathcal H)\le q\Pr(S\mid\mathcal H)$.
The start events are disjoint and cover $E_{j+1}$, so summing gives
the inequality in “Meals per window”. This argument can be made on
the full-probability set of legal games that fill the board.
