import CutSpec

/-!
# Conditioning the short completion bound, and the dichotomy for M
-/

open MeasureTheory
namespace Cutoff
noncomputable section
universe u

variable {Ω : Type u} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {n K : ℕ} {p : Process Ω n K} {δ : ℝ}

/-- The last recorded time is measurable even when the process stops early. -/
theorem Valid.measurable_lastTime (v : Valid μ p) : Measurable[m, ⊤] p.lastTime := by
  intro s _
  have he : p.lastTime ⁻¹' s = ⋃ k, (p.σ ⁻¹' {k}) ∩
      (p.P k ⁻¹' {q | q.length - 1 ∈ s}) := by
    ext ω
    simp [Process.lastTime, Process.time]
  rw [he]
  exact MeasurableSet.iUnion fun k => (v.count trivial).inter (v.prefixes k trivial)

theorem Valid.measurable_short (v : Valid μ p) (δ : ℝ) : MeasurableSet (p.short δ) := by
  change MeasurableSet ((p.σ ⁻¹' {K}) ∩ (p.lastTime ⁻¹' {t | (t : ℝ) < limit n K δ}))
  exact (v.count trivial).inter (v.measurable_lastTime trivial)

theorem bound_le_half (hK : 2^56 ≤ K) : bound K ≤ 1 / 2 := by
  have h3 : (3 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (show 3 ≤ K from le_trans (by norm_num) hK)
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

variable [IsProbabilityMeasure μ]

/-- Test the conditional expectation on all initial events. On the space with
only the initial sigma-algebra these are all the measurable sets. -/
theorem conditional (v : Valid μ p) (h : Params n K δ)
    (hi : ∀ H : Set Ω, MeasurableSet[p.I] H →
      μ.real (H ∩ p.short δ) ≤ bound K * μ.real H) :
    (∀ᵐ ω ∂μ, μ[(p.short δ).indicator (fun _ => (1 : ℝ)) | p.I] ω ≤ bound K) ∧
      bound K ≤ 1 / 2 := by
  refine ⟨?_, bound_le_half h.K_large⟩
  have hm : p.I ≤ m := (v.initial_le 0).trans (v.pre_le 0)
  have hE := v.measurable_short δ
  have hf : Integrable ((p.short δ).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator hE
  refine ae_of_ae_trim hm ?_
  refine ae_le_of_forall_setIntegral_le
    (Integrable.trim hm integrable_condExp stronglyMeasurable_condExp)
    (integrable_const (bound K)) ?_
  intro H hH _
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hH,
    ← setIntegral_trim hm stronglyMeasurable_const hH,
    setIntegral_condExp hm hf hH, setIntegral_indicator hE, setIntegral_const,
    setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, mul_comm _ (bound K)]
  exact hi H hH

/-- For M every early stop is a blockage. At the threshold itself the elapsed
time belongs to the long-time event. -/
theorem dichotomy (hc : CutoffClaim.{u}) : MClaim.{u} := by
  intro n K δ h Ω m μ hμ p v _hM
  obtain ⟨hae, hb⟩ := hc n K δ h Ω μ p v
  have hm : p.I ≤ m := (v.initial_le 0).trans (v.pre_le 0)
  have hE := v.measurable_short δ
  have hshort : μ.real (p.short δ) ≤ 1 / 2 := by
    have hi := integral_mono_ae integrable_condExp (integrable_const (bound K)) hae
    rw [integral_condExp hm, integral_indicator_const _ hE, smul_eq_mul, mul_one,
      integral_const, probReal_univ, one_smul] at hi
    exact hi.trans hb
  have hcover : (p.short δ)ᶜ = {ω | p.σ ω < K} ∪
      {ω | limit n K δ ≤ (p.lastTime ω : ℝ)} := by
    ext ω
    have hle := (v.record ω).count
    simp only [Process.short, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
    rw [not_and_or, not_lt, lt_iff_le_and_ne, and_iff_right hle]
  have hsum := measureReal_union_le (μ := μ)
    {ω | p.σ ω < K} {ω | limit n K δ ≤ (p.lastTime ω : ℝ)}
  rw [← hcover, probReal_compl_eq_one_sub hE] at hsum
  by_contra! hboth
  linarith [hboth.1, hboth.2]

end
end Cutoff
