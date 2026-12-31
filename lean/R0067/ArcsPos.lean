import R0067.ArcsBase

/-! The doubled coordinates separate all vertices. The midpoint of a head
step lies on a coarse grid line exactly when that step changes block. -/

namespace R0067.Compressed

open Partition

noncomputable section
variable {n : ℕ} [Scale n] {u : Cell n} {p : List (Cell n)}

private theorem cut_iff (hn : 2 ^ 40 ≤ n) {x y : Fin n}
    (h : Nat.dist x.val y.val ≤ 1) :
    (∃ i, x.val + y.val + 1 = 2 * cut n i) ↔ piece hn x ≠ piece hn y := by
  constructor
  · rintro ⟨i, hi⟩ he
    have hx := piece_bounds hn x
    have hy := piece_bounds hn y
    rw [he] at hx
    rcases le_or_gt i (piece hn y).val with hle|hlt
    · have := cut_mono n hle
      omega
    · have := cut_mono n (show (piece hn y).val + 1 ≤ i from hlt)
      omega
  · intro he
    have hne : x ≠ y := fun hxy => he (congrArg (piece hn) hxy)
    unfold Nat.dist at h
    rcases (show x.val + 1 = y.val ∨ y.val + 1 = x.val by omega) with hxy|hyx
    · have := (piece_cross hn hxy he).2
      exact ⟨(piece hn y).val, by omega⟩
    · have := (piece_cross hn hyx he.symm).2
      exact ⟨(piece hn x).val, by omega⟩

theorem mid_line_iff (hn : 2 ^ 40 ≤ n) {e : Edge n} (he : Adj e.1 e.2) :
    OnLine n (mid e) ↔ block hn e.1 ≠ block hn e.2 := by
  unfold Adj at he
  simp only [OnLine, mid, cut_iff hn (show Nat.dist e.1.1.val e.2.1.val ≤ 1 by omega),
    cut_iff hn (show Nat.dist e.1.2.val e.2.2.val ≤ 1 by omega), block, ne_eq,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  tauto

theorem center_off_line (n : ℕ) [Scale n] (u : Cell n) : ¬ OnLine n (center u) := by
  simp only [OnLine, center]
  rintro (⟨i,h⟩|⟨i,h⟩) <;> omega

theorem corner_injective (hn : 2 ^ 40 ≤ n) : Function.Injective (corner n) := by
  intro x y h
  simp only [corner, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext ((cut_strictMono hn).injective (by omega)))
    (Fin.ext ((cut_strictMono hn).injective (by omega)))

theorem center_injective (n : ℕ) : Function.Injective (center (n := n)) := by
  intro x y h
  simp only [center, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem corner_ne_center (x : Cell (m n + 1)) (u : Cell n) : corner n x ≠ center u := by
  simp only [corner, center, ne_eq, Prod.mk.injEq]
  omega

theorem corner_ne_mid (x : Cell (m n + 1)) {e : Edge n} (he : Adj e.1 e.2) :
    corner n x ≠ mid e := by
  simp only [corner, mid, ne_eq, Prod.mk.injEq]
  simp only [Adj, Nat.dist] at he
  omega

omit [Scale n] in
theorem center_ne_mid (u : Cell n) {e : Edge n} (he : Adj e.1 e.2) :
    center u ≠ mid e := by
  simp only [center, mid, ne_eq, Prod.mk.injEq]
  simp only [Adj, Nat.dist] at he
  omega

omit [Scale n] in
theorem mid_inj_edges (hc : (u :: p).IsChain Adj) (hd : (u :: p).Nodup)
    {e f : Edge n} (he : e ∈ Segment.edges u p) (hf : f ∈ Segment.edges u p)
    (heq : mid e = mid f) : e = f := by
  have hm : twiceMidpoint e = twiceMidpoint f := by
    simp only [mid, Prod.mk.injEq] at heq
    simp only [twiceMidpoint, Prod.mk.injEq]
    omega
  rcases edge_eq_or_swap_of_midpoint (Segment.edges_adj hc he) (Segment.edges_adj hc hf)
      hm with h | h
  · exact h
  · exact (Segment.edges_no_reverse hd he (h.symm ▸ hf)).elim

theorem pos_injective (hn : 2 ^ 40 ≤ n) (hc : (u :: p).IsChain Adj)
    (hd : (u :: p).Nodup) (he : crossings (block hn) u p ≠ []) :
    Function.Injective (pos hn u p) := by
  have hp : p ≠ [] := by
    rintro rfl
    simp [crossings, Segment.edges] at he
  have hu : u ≠ (u :: p).getLast (by simp) := by
    rw [List.getLast_cons hp]
    intro h
    exact (List.nodup_cons.mp hd).1 (h.symm ▸ List.getLast_mem hp)
  have ha (e : Crossing (crossings (block hn) u p)) : Adj e.val.1 e.val.2 :=
    Segment.edges_adj hc (mem_crossings.mp e.property).1
  rintro (x|e|_|_) (y|f|_|_) h
  all_goals simp only [pos] at h
  · exact congrArg Sum.inl (corner_injective hn h)
  · exact (corner_ne_mid x (ha f) h).elim
  · exact (corner_ne_center x _ h).elim
  · exact (corner_ne_center x _ h).elim
  · exact (corner_ne_mid y (ha e) h.symm).elim
  · have hef : e = f := Subtype.ext (mid_inj_edges hc hd
      (mem_crossings.mp e.property).1 (mem_crossings.mp f.property).1 h)
    rw [hef]
  · exact (center_ne_mid _ (ha e) h.symm).elim
  · exact (center_ne_mid _ (ha e) h.symm).elim
  · exact (corner_ne_center y _ h.symm).elim
  · exact (center_ne_mid _ (ha f) h).elim
  · rfl
  · exact (hu (center_injective n h)).elim
  · exact (corner_ne_center y _ h.symm).elim
  · exact (center_ne_mid _ (ha f) h).elim
  · exact (hu (center_injective n h.symm)).elim
  · rfl

end
end R0067.Compressed

#print axioms R0067.Compressed.pos_injective
#print axioms R0067.Compressed.mid_line_iff
