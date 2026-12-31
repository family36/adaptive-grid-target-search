import CutCount
import CutCoverSpec
import CutShift
import CutDescribe

/-! From the shift average and the two-word descriptions to a deterministic cover. -/

open R0067
namespace Cutoff

/-- Labeling the moved path or pulling the labels back gives the same crossing count. -/
private theorem crossings_map_length {n N R : ℕ} (e : Cell n → Cell N)
    (f : Cell N → Fin R) (u : Cell n) (p : List (Cell n)) :
    (crossings f (e u) (p.map e)).length = (crossings (fun x => f (e x)) u p).length := by
  unfold crossings
  induction p generalizing u with
  | nil => rfl
  | cons v p ih =>
    simp only [List.map_cons, Segment.edges, List.filter_cons]
    split <;> simp only [List.length_cons, ih]

/-- For every short path, at least half of all shifts admit a description
in the family fixed by that shift before the path or targets are chosen. -/
theorem geometry {n K : ℕ} {δ : ℝ} (h : Params n K δ) : Cover n K δ := by
  obtain ⟨b, d, hs, hlen⟩ := sizes h
  have hd : d ^ 2 ≤ 16 * K :=
    (Nat.pow_le_pow_left (Nat.le_succ d) 2).trans ((Nat.le_add_right _ 2).trans hs.cells)
  refine ⟨b, fun s => families K (hs.tile s), hs.bp,
    fun s => families_card (hs.tile s) h.K_large hd,
    fun s => families_small (hs.tile s), ?_⟩
  intro u p xs hnodup hchain hshort hsub
  have hp : 2 ^ 51 * p.length ≤ b * K ^ 2 := by
    have hp' : (2 : ℝ) ^ 51 * p.length ≤ (b : ℝ) * (K : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hshort.le (by positivity)).trans hlen
    exact_mod_cast hp'
  refine (Size.many hs u p hchain hp).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro s hgood
  have hcross := (Finset.mem_filter.mp hgood).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, families_cover ?_⟩
  let _ := hs.scale
  refine describe hs.large (hs.move s) (hs.move s u) (p.map (hs.move s)) xs
    h.K_large hs.cells (hs.fiber s) ?_ ?_ ?_ ?_
  · change ((u :: p).map (hs.move s)).IsChain Adj
    rw [List.isChain_map]
    exact hchain.imp fun {_ _} => hs.move_adj s
  · exact hnodup.map (hs.move_inj s)
  · have hsub' := hsub.map (hs.move s)
    rw [List.map_ofFn] at hsub'
    exact hsub'
  · rw [crossings_map_length]
    exact hcross

end Cutoff
