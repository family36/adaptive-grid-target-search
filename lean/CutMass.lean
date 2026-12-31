import CutPath
import CutMassAux
import CutCoverSpec
import CutDraw
import CutConditional

/-!
# From the deterministic covering and the fixed-draw bound to an initial-event inequality
-/

open R0067 MeasureTheory
namespace Cutoff
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n K : ℕ} {p : Process Ω n K} {δ : ℝ}

/-- Cover a short successful record for at least half the shifts. Each shift uses
the union over its prescribed family. This union may include longer paths. -/
theorem Valid.integrated (v : Valid μ p) (h : Params n K δ) (hc : Cover n K δ)
    (H : Set Ω) (hH : MeasurableSet[p.I] H) :
    μ.real (H ∩ p.short δ) ≤ bound K * μ.real H := by
  classical
  obtain ⟨b, family, hb, hcount, hsmall, hcover⟩ := hc
  let B : Cell b → Set Ω := fun s => ⋃ D ∈ family s, H ∩ p.hits D
  have hH' : MeasurableSet H := ((v.initial_le 0).trans (v.pre_le 0)) _ hH
  have hB : ∀ s, MeasurableSet (B s) := fun s =>
    MeasurableSet.biUnion (family s).finite_toSet.countable fun D _ =>
      hH'.inter (v.measurable_hits D)
  have hcard : Fintype.card (Cell b) = b^2 := by simp [Cell, pow_two]
  have hpos : 0 < Fintype.card (Cell b) := by rw [hcard]; positivity
  rw [← combine_bound K, mul_assoc (2 : ℝ), mul_assoc _ _ (μ.real H)]
  refine mass_of_many hpos _ B (hH'.inter (v.measurable_short δ)) hB ?_ _ ?_
  · rintro ω ⟨hω, he⟩
    obtain ⟨q, xs, hq, htime, hsub, hdraw⟩ := (v.record ω).complete he
    have hgood := hcover (p.start ω) q xs (hq ▸ (v.record ω).simple)
      (hq ▸ (v.record ω).chain) htime hsub
    rw [hcard]
    refine hgood.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
    intro s hs
    obtain ⟨hs', D, hD, hx⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hs', ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨D, hD, hω, he.1, fun j => ⟨xs j, hx j, hdraw j⟩⟩
  · intro s
    calc
      μ.real (B s) ≤ ∑ D ∈ family s, μ.real (H ∩ p.hits D) :=
        measureReal_biUnion_finset_le (family s) (fun D => H ∩ p.hits D)
      _ ≤ ∑ _D ∈ family s, (1 / 2 : ℝ)^K * μ.real H :=
        Finset.sum_le_sum fun D hD => v.hits_bound h D (hsmall s D hD) H hH
      _ ≤ (2 : ℝ)^((K : ℝ)/16) * ((1 / 2 : ℝ)^K * μ.real H) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcount s)
          (mul_nonneg (by positivity) measureReal_nonneg)

end Cutoff
