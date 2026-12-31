import CutSpec

/-! # Regression check for information available before a draw -/

open R0067 MeasureTheory
namespace Cutoff
universe u

variable {Ω : Type u} {n K k : ℕ} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Process Ω n K}

/-- A disclosed bit cannot predict, on a positive-probability branch, membership
in a region covering at most half of the currently available draw set. -/
theorem Valid.disclosed_prediction_null (v : Valid μ p) (hk : k < K)
    (H : Set Ω) (D : Finset (Cell n)) (hH : MeasurableSet[p.disclosed k] H)
    (hr : H ⊆ p.R k) (hd : H ⊆ p.drawIn k D)
    (hhalf : ∀ ω ∈ H, 2 * (p.F k ω ∩ D).card ≤ (p.F k ω).card) :
    μ.real H = 0 := by
  have hu := v.uniform k hk H (v.randomness k H hH) hr D
  rw [Set.inter_eq_self_of_subset_left hd] at hu
  have hle : μ.real H ≤ (1 / 2 : ℝ) * μ.real H := by
    refine hu.le.trans ((Real.le_norm_self _).trans
      (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ H) fun ω hω => ?_))
    obtain ⟨x, hx, _⟩ := ((v.record ω).drawn k (hr hω)).2.2.2.2
    have hpos : 0 < ((p.F k ω).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hpos (by norm_num),
      one_mul, mul_comm]
    exact_mod_cast hhalf ω hω
  exact le_antisymm (by linarith only [hle]) measureReal_nonneg

end Cutoff
