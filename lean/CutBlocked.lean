import CutSpec

/-!
# Identifying early stops with actual blockages in M

The upper bound for short completion controls the union of early stopping and
long elapsed time. Here the rule for M identifies exactly the early stops
that appear in the original dichotomy, using the observed draws.
-/

open MeasureTheory
namespace Cutoff
universe u

variable {Ω : Type u} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {n K : ℕ} {p : Process Ω n K} {δ : ℝ}

/-- An early stop in M has an inaccessible draw at the first uncompleted
stage. Conversely, an inaccessible draw forces the process to stop there. -/
theorem Process.IsM.early_iff_blocked (hM : p.IsM) (v : Valid μ p) (ω : Ω) :
    p.σ ω < K ↔ ∃ k < K, ∃ x, p.a k ω = some x ∧ ¬ p.CanReach k ω x := by
  constructor
  · intro he
    exact ⟨p.σ ω, he, (hM ω he).2⟩
  · rintro ⟨k, hk, x, ha, hx⟩
    rw [((v.record ω).blocked k x ha hx).1]
    exact hk

theorem Process.IsM.early_eq_blocked (hM : p.IsM) (v : Valid μ p) :
    {ω | p.σ ω < K} = {ω | ∃ k < K, ∃ x, p.a k ω = some x ∧ ¬ p.CanReach k ω x} :=
  Set.ext (hM.early_iff_blocked v)

theorem Process.IsM.measurable_blocked (hM : p.IsM) (v : Valid μ p) :
    MeasurableSet {ω | ∃ k < K, ∃ x, p.a k ω = some x ∧ ¬ p.CanReach k ω x} := by
  rw [← hM.early_eq_blocked v]
  exact v.count (t := {k | k < K}) trivial

/-- The first alternative now explicitly refers to the inaccessible target. -/
theorem MClaim.blocked_dichotomy (hc : MClaim.{u}) (h : Params n K δ)
    [IsProbabilityMeasure μ] (v : Valid μ p) (hM : p.IsM) :
    1 / 4 ≤ μ.real {ω | ∃ k < K, ∃ x, p.a k ω = some x ∧ ¬ p.CanReach k ω x} ∨
    1 / 4 ≤ μ.real {ω | limit n K δ ≤ (p.lastTime ω : ℝ)} := by
  rw [← hM.early_eq_blocked v]
  exact hc n K δ h Ω μ p v hM

end Cutoff
