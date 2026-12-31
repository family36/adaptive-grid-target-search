import R0067.Arcs
import R0067.Plane

/-!
# Planarity of the compressed graph when there is a boundary crossing

The dilation used for the drawing does not change the vertices of `actual`.
A crossing is needed here both for connectedness and to separate the endpoints.
-/

namespace R0067.Compressed

theorem actual_plane {n : ℕ} [Scale n] (hn : 2 ^ 40 ≤ n) {u : Cell n} {p : List (Cell n)}
    (hc : (u :: p).IsChain Adj) (hd : (u :: p).Nodup) (he : crossings (block hn) u p ≠ []) :
    ∃ rot : Kasteleyn.RotationSystem (actual hn u p), rot.IsPlane := by
  obtain ⟨t⟩ : Nonempty (Plane.Paths (actual hn u p)) := paths hn hc hd he
  exact t.isPlane (actual_connected hn hc hd he) (actual_nonempty_dart hn hd)

end R0067.Compressed

#check R0067.Compressed.actual_plane
#print axioms R0067.Compressed.actual_plane
