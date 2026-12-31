import R0067.GraphWalk
import R0067.ArcsBase

/-! The compressed graph of a simple path, for an arbitrary scale. -/

namespace R0067.Compressed

open Partition Classical

variable {n : ℕ} [Scale n] {u : Cell n} {p : List (Cell n)}

noncomputable abbrev actual (hn : 2 ^ 40 ≤ n) (u : Cell n) (p : List (Cell n)) :=
  graph (coarse hn) (crossings (block hn) u p)

theorem adjacent_blocks (hn : 2 ^ 40 ≤ n) (hc : (u :: p).IsChain Adj) :
    ∀ e ∈ crossings (block hn) u p, Adj (coarse hn e.1) (coarse hn e.2) := by
  intro e he
  obtain ⟨he, hne⟩ := mem_crossings.mp he
  exact block_adj hn (Segment.edges_adj hc he) hne

theorem actual_connected (hn : 2 ^ 40 ≤ n) (hc : (u :: p).IsChain Adj)
    (hd : (u :: p).Nodup) (he : crossings (block hn) u p ≠ []) :
    (actual hn u p).Connected :=
  connected he (crossings_nodup hd) (adjacent_blocks hn hc)

theorem actual_nonempty_dart (hn : 2 ^ 40 ≤ n) (hd : (u :: p).Nodup) :
    Nonempty (actual hn u p).Dart :=
  nonempty_dart (coarse hn) (crossings_nodup hd)

end R0067.Compressed
