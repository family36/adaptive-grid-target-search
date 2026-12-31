import LeanPool.PlanarSeparator.PlanarSeparator.Separator

/-!
# G2. Area-weighted recursive separation

Each point of `X` contributes one unit of area at its assigned vertex.  We may
stop on any induced vertex set carrying at most one sixteenth of the total,
including sets of weight zero.  Only the positive-weight branches need the
normalized induced separator theorem.
-/

namespace Cutoff

open Finset

namespace Sep

variable {X V : Type} [Fintype X] [DecidableEq V]

private def mass (a : X → V) (U : Finset V) : ℕ :=
  (univ.filter fun x => a x ∈ U).card

private theorem mass_mono (a : X → V) {U W : Finset V} (h : U ⊆ W) :
    mass a U ≤ mass a W := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp hx).2⟩

variable [Fintype V] {G : SimpleGraph V}

/-- Divide by the total area of the current node.  The assignment need not be
injective or surjective.  After using the separator, return to integer areas. -/
private theorem bisect [DecidableRel G.Adj] {rot : Kasteleyn.RotationSystem G}
    (hp : rot.IsPlane) (a : X → V) (U : Finset V) (hu : 0 < mass a U) :
    ∃ S A B, PlanarSeparator.IsSeparation G U S A B ∧
      (S.card : ℝ) ≤ 6 * √(Fintype.card V : ℝ) ∧
      3 * mass a A ≤ 2 * mass a U ∧ 3 * mass a B ≤ 2 * mass a U := by
  let w : V → ℝ := fun v => ((univ.filter fun x => a x = v).card : ℝ) / mass a U
  have hw : ∀ v, 0 ≤ w v := fun v => by unfold w; positivity
  have hsum (T : Finset V) : ∑ v ∈ T, w v = (mass a T : ℝ) / mass a U := by
    unfold w mass
    rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  have htotal : ∑ v ∈ U, w v ≤ 1 := by
    rw [hsum, div_self (by positivity : (mass a U : ℝ) ≠ 0)]
  have hchild (T : Finset V) (ht : ∑ v ∈ T, w v ≤ 2 / 3) :
      3 * mass a T ≤ 2 * mass a U := by
    rw [hsum, div_le_div_iff₀ (by positivity) (by norm_num), mul_comm] at ht
    exact_mod_cast ht
  obtain ⟨S, A, B, hsep, hs, ha, hb⟩ :=
    PlanarSeparator.planar_separator_induce hp U hw htotal
  refine ⟨S, A, B, hsep, hs.trans ?_, hchild A ha, hchild B hb⟩
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_univ U))) (by norm_num)

/-- The cost is at most `(2^d - 1) * 6√v`, written with one extra unit on both
sides so that the two child bounds add directly at a split. -/
private def feasible (G : SimpleGraph V) (a : X → V) (U : Finset V) (d : ℕ) : Prop :=
  ∃ (Z : Finset V) (c : V → ℕ),
    (Z.card : ℝ) + 6 * √(Fintype.card V : ℝ) ≤ (2 : ℝ)^d * (6 * √(Fintype.card V : ℝ)) ∧
    (∀ x, c x < 2^d) ∧
    (∀ x ∈ U \ Z, ∀ y ∈ U \ Z, G.Adj x y → c x = c y) ∧
    ∀ i, 16 * mass a ((U \ Z).filter fun v => c v = i) ≤ Fintype.card X

private theorem leaf {a : X → V} {U : Finset V} {d : ℕ}
    (h : 16 * mass a U ≤ Fintype.card X) : feasible G a U d := by
  refine ⟨∅, fun _ => 0, ?_, fun _ => by positivity, fun _ _ _ _ _ => rfl, ?_⟩
  · rw [card_empty, Nat.cast_zero, zero_add]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · intro i
    exact (Nat.mul_le_mul_left 16 (mass_mono a ((filter_subset _ _).trans sdiff_subset))).trans h

private theorem next_area {d m k n : ℕ}
    (h : 16 * 2^(d+1) * m ≤ 3^(d+1) * n) (hk : 3 * k ≤ 2 * m) :
    16 * 2^d * k ≤ 3^d * n := by
  apply Nat.le_of_mul_le_mul_left (c := 3) _ (by decide)
  calc
    3 * (16 * 2^d * k) = 16 * 2^d * (3 * k) := by ring
    _ ≤ 16 * 2^d * (2 * m) := Nat.mul_le_mul_left _ hk
    _ = 16 * 2^(d+1) * m := by rw [pow_succ]; ring
    _ ≤ 3^(d+1) * n := h
    _ = 3 * (3^d * n) := by rw [pow_succ]; ring

/-- The two halves use disjoint palettes, distinguished by the low bit.
Outside the deleted vertices every edge stays in one of the two halves. -/
private theorem join {a : X → V} {U S A B : Finset V} {d : ℕ}
    (hsep : PlanarSeparator.IsSeparation G U S A B)
    (hs : (S.card : ℝ) ≤ 6 * √(Fintype.card V : ℝ))
    (ha : feasible G a A d) (hb : feasible G a B d) : feasible G a U (d+1) := by
  obtain ⟨Za, ca, hza, hra, hea, hma⟩ := ha
  obtain ⟨Zb, cb, hzb, hrb, heb, hmb⟩ := hb
  let Z := S ∪ (Za ∪ Zb)
  let c : V → ℕ := fun v => if v ∈ A then 2 * ca v else 2 * cb v + 1
  have side (v : V) (hv : v ∈ U \ Z) :
      (v ∈ A \ Za ∧ c v = 2 * ca v) ∨ (v ∈ B \ Zb ∧ c v = 2 * cb v + 1) := by
    obtain ⟨hu, hz⟩ := mem_sdiff.mp hv
    have hoff : v ∉ S ∧ v ∉ Za ∧ v ∉ Zb := by simpa [Z] using hz
    rw [← hsep.union_eq] at hu
    have hv' : v ∈ A ∨ v ∈ B := by simpa [hoff.1] using hu
    rcases hv' with h | h
    · exact Or.inl ⟨mem_sdiff.mpr ⟨h, hoff.2.1⟩, ite_eq_left h⟩
    · exact Or.inr ⟨mem_sdiff.mpr ⟨h, hoff.2.2⟩, ite_eq_right (disjoint_right.mp hsep.disjoint h)⟩
  refine ⟨Z, c, ?_, ?_, ?_, ?_⟩
  · have hcard : (Z.card : ℝ) ≤ S.card + ((Za.card : ℝ) + Zb.card) := by
      exact_mod_cast (card_union_le S (Za ∪ Zb)).trans
        (Nat.add_le_add_left (card_union_le Za Zb) S.card)
    rw [pow_succ]
    linarith only [hcard, hs, hza, hzb]
  · intro v
    rw [pow_succ]
    have ha := hra v
    have hb := hrb v
    unfold c
    split <;> omega
  · intro x hx y hy hxy
    rcases side x hx with ⟨xa, cx⟩ | ⟨xb, cx⟩ <;>
      rcases side y hy with ⟨ya, cy⟩ | ⟨yb, cy⟩
    · rw [cx, cy, hea x xa y ya hxy]
    · exact (hsep.not_adj x (mem_sdiff.mp xa).1 y (mem_sdiff.mp yb).1 hxy).elim
    · exact (hsep.not_adj y (mem_sdiff.mp ya).1 x (mem_sdiff.mp xb).1 hxy.symm).elim
    · rw [cx, cy, heb x xb y yb hxy]
  · intro i
    by_cases hi : i % 2 = 0
    · refine (Nat.mul_le_mul_left 16 (mass_mono a ?_)).trans (hma (i / 2))
      intro v hv
      obtain ⟨hv, hcv⟩ := mem_filter.mp hv
      rcases side v hv with ⟨h, hc⟩ | ⟨h, hc⟩
      · exact mem_filter.mpr ⟨h, by omega⟩
      · omega
    · refine (Nat.mul_le_mul_left 16 (mass_mono a ?_)).trans (hmb (i / 2))
      intro v hv
      obtain ⟨hv, hcv⟩ := mem_filter.mp hv
      rcases side v hv with ⟨h, hc⟩ | ⟨h, hc⟩
      · omega
      · exact mem_filter.mpr ⟨h, by omega⟩

/-- With `d` levels remaining, the area invariant is exactly the condition
that multiplying the current mass by `(2/3)^d` reaches the desired threshold. -/
private theorem subtree [DecidableRel G.Adj] {rot : Kasteleyn.RotationSystem G}
    (hp : rot.IsPlane) (a : X → V) (d : ℕ) (U : Finset V)
    (h : 16 * 2^d * mass a U ≤ 3^d * Fintype.card X) : feasible G a U d := by
  induction d generalizing U with
  | zero => exact leaf (by simpa using h)
  | succ d ih =>
    by_cases hstop : 16 * mass a U ≤ Fintype.card X
    · exact leaf hstop
    obtain ⟨S, A, B, hsep, hs, ha, hb⟩ := bisect hp a U (by omega)
    exact join hsep hs (ih A (next_area h ha)) (ih B (next_area h hb))

/-- The strong vertex bound suffices because `(127 * 6)^2 * 5 < 2048^2`.
Positivity of `K` makes the last inequality strict. -/
private theorem total_cost {K v z : ℕ} (hk : 2^56 ≤ K) (hv : 2^52 * v ≤ 5*K^2)
    (hz : (z : ℝ) + 6 * √(v : ℝ) ≤ (2 : ℝ)^7 * (6 * √(v : ℝ))) :
    2^15 * z < K := by
  have hk' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hv' : (2 : ℝ)^52 * v ≤ 5 * (K : ℝ)^2 := by exact_mod_cast hv
  have hz' : (z : ℝ) ≤ 127 * (6 * √(v : ℝ)) := by
    norm_num at hz
    linarith only [hz]
  have hsq : ((2 : ℝ)^15 * (127 * (6 * √(v : ℝ))))^2 < (K : ℝ)^2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg v)]
    linarith only [hv', pow_pos hk' 2]
  have hlt := (sq_lt_sq₀ (by positivity) hk'.le).mp hsq
  exact_mod_cast lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz' (by positivity)) hlt

end Sep

/-- Remove `z` vertices with `2^15 * z < K` and assign at most 128 colors so that
every surviving edge is monochromatic and the surviving area of any color is
at most one sixteenth of the original area. -/
theorem separate {X V : Type} [Fintype X] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {rot : Kasteleyn.RotationSystem G}
    (hp : rot.IsPlane) (a : X → V) {K : ℕ} (hk : 2^56 ≤ K)
    (hv : 2^52 * Fintype.card V ≤ 5*K^2) :
    ∃ (Z : Finset V) (c : V → Fin 128), 2^15 * Z.card < K ∧
      (∀ x y, x ∉ Z → y ∉ Z → G.Adj x y → c x = c y) ∧
      ∀ i, 16 * (Finset.univ.filter fun x => a x ∉ Z ∧ c (a x) = i).card ≤ Fintype.card X := by
  have hroot : 16 * 2^7 * Sep.mass a univ ≤ 3^7 * Fintype.card X := by
    rw [show Sep.mass a univ = Fintype.card X by simp [Sep.mass]]
    exact Nat.mul_le_mul_right _ (by decide)
  obtain ⟨Z, f, hz, hr, he, hm⟩ := Sep.subtree hp a 7 univ hroot
  let c : V → Fin 128 := fun x => ⟨f x, hr x⟩
  refine ⟨Z, c, Sep.total_cost hk hv hz, ?_, ?_⟩
  · intro x y hx hy hxy
    exact Fin.ext (he x (mem_sdiff.mpr ⟨mem_univ _, hx⟩) y
      (mem_sdiff.mpr ⟨mem_univ _, hy⟩) hxy)
  · intro i
    simpa [Sep.mass, c, Fin.ext_iff] using hm i.val

end Cutoff
