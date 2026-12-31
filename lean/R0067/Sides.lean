import R0067.ArcsPos
import R0067.SidesWalk

/-!
# Boundary arcs of the compressed graph

Consecutive compressed vertices on a coarse side are joined by a straight
unit lattice path. An intersection of two perpendicular sides is a corner.
On a common line only identical directed arcs can share a nonvertex.
-/

namespace R0067.Compressed

open SideArc

theorem side_drawing {n : ℕ} [Scale n] (hn : 2 ^ 40 ≤ n) {u : Cell n} {p : List (Cell n)}
    (hc : (u :: p).IsChain Adj) (hd : (u :: p).Nodup)
    (he : crossings (block hn) u p ≠ []) :
    Drawing (pos hn u p) (sidePair hn u p) (OnLine n) := by
  have hi := pos_injective hn hc hd he
  refine ⟨Straight n (pos hn u p), ?_, fun _ _ _ h => h.toArc,
    fun _ _ _ _ h hq _ => h.onLine hq, ?_⟩
  · intro a b hab
    obtain ⟨haxis, h₁, h₂, hv⟩ := pair_bounds hn hc hi hab
    exact straight_exists haxis h₁ h₂ hv
  · intro a b l c d k q hl hk hql hqk hne
    exact Straight.overlap hi (fun i j => ⟨.inl (i, j), rfl⟩) hl hk hql hqk hne

end R0067.Compressed

#check R0067.Compressed.side_drawing
#print axioms R0067.Compressed.side_drawing
