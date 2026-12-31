import CutSpec

/-! Integrate a pointwise lower bound on the number of covering shifts. -/

open MeasureTheory
namespace Cutoff
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

open scoped Classical in
/-- If at least half the indices cover each point of A, the uniform bound on the
measure of one covering event loses at most a factor of two. No conditioning on a
successful index, nor independence hypothesis on the original space, is needed. -/
theorem mass_of_many {ι : Type} [Fintype ι] (hi : 0 < Fintype.card ι)
    (A : Set Ω) (B : ι → Set Ω) (ha : MeasurableSet A) (hb : ∀ i, MeasurableSet (B i))
    (hmany : ∀ ω ∈ A, Fintype.card ι ≤ 2 * (Finset.univ.filter fun i => ω ∈ B i).card)
    (c : ℝ) (hmass : ∀ i, μ.real (B i) ≤ c) :
    μ.real A ≤ 2 * c := by
  let f : ι → Ω → ℝ := fun i => (B i).indicator 1
  have hint : ∀ i ∈ Finset.univ, Integrable (f i) μ :=
    fun i _ => (integrable_const (1 : ℝ)).indicator (hb i)
  have hpoint : ∀ ω, (Fintype.card ι : ℝ) * A.indicator 1 ω ≤ 2 * ∑ i, f i ω := by
    intro ω
    have heq : ∑ i, f i ω = ((Finset.univ.filter fun i => ω ∈ B i).card : ℝ) := by
      simp only [f, Set.indicator, Pi.one_apply, Finset.sum_boole]
    rw [heq]
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      exact_mod_cast hmany ω h
    · rw [Set.indicator_of_notMem h, mul_zero]
      positivity
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hi
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    (Fintype.card ι : ℝ) * μ.real A =
        ∫ ω, (Fintype.card ι : ℝ) * A.indicator 1 ω ∂μ := by
          rw [integral_const_mul, integral_indicator_one ha]
    _ ≤ ∫ ω, 2 * ∑ i, f i ω ∂μ :=
      integral_mono (((integrable_const (1 : ℝ)).indicator ha).const_mul _)
        ((integrable_finsetSum _ hint).const_mul _) hpoint
    _ = 2 * ∑ i, μ.real (B i) := by
      rw [integral_const_mul, integral_finsetSum _ hint]
      exact congrArg (fun z : ℝ => 2 * z)
        (Finset.sum_congr rfl fun i _ => integral_indicator_one (hb i))
    _ ≤ 2 * ∑ _i : ι, c :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hmass i) (by norm_num)
    _ = (Fintype.card ι : ℝ) * (2 * c) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_left_comm]

/-- Combine the shift factor, candidate count, and exact K-fold draw factor. -/
theorem combine_bound (K : ℕ) :
    2 * ((2 : ℝ) ^ ((K : ℝ) / 16) * (1 / 2 : ℝ)^K) = bound K := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  unfold bound
  rw [show 1 - 15 * (K : ℝ) / 16 = 1 + ((K : ℝ) / 16 - (K : ℝ)) by ring,
    Real.rpow_add h2, Real.rpow_one, Real.rpow_sub h2, Real.rpow_natCast, one_div,
    inv_pow, div_eq_mul_inv _ ((2 : ℝ)^K)]

end Cutoff
