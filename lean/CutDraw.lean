import CutSpec

/-! # Iterating the draw bound, allowing abandonment after the draw -/

open R0067 MeasureTheory
namespace Cutoff
noncomputable section
universe u

variable {Ω : Type u} {n K : ℕ}

/-- Completion with every draw in its prescribed region. -/
def Process.hits (p : Process Ω n K) (D : Fin K → Finset (Cell n)) : Set Ω :=
  {ω | p.σ ω = K ∧ ∀ j : Fin K, ω ∈ p.drawIn j.val (D j)}

variable [m : MeasurableSpace Ω] {μ : Measure Ω} {p : Process Ω n K} {δ : ℝ}

namespace Valid

theorem measurable_hits (v : Valid μ p) (D : Fin K → Finset (Cell n)) :
    MeasurableSet (p.hits D) := by
  change MeasurableSet (p.σ ⁻¹' {K} ∩ {ω | ∀ j : Fin K, ω ∈ p.drawIn j.val (D j)})
  rw [Set.ofPred_forall]
  refine (v.count (t := {K}) trivial).inter (MeasurableSet.iInter fun j => ?_)
  exact v.draws j.val (t := {a | ∃ x ∈ D j, a = some x}) trivial

/-- The first k targets were reached and all fell in their prescribed regions. -/
private def prefixHits (p : Process Ω n K) (D : Fin K → Finset (Cell n)) (k : ℕ) : Set Ω :=
  {ω | k ≤ p.σ ω ∧ ∀ j : Fin K, j.val < k → ω ∈ p.drawIn j.val (D j)}

/-- A decision to draw implies that all earlier targets have been reached.
Only the earlier draws on this branch need to belong to the pre-draw information. -/
private theorem measurable_before (v : Valid μ p) (D : Fin K → Finset (Cell n)) (k : ℕ) :
    MeasurableSet[p.pre k] (p.R k ∩ prefixHits p D k) := by
  have heq : p.R k ∩ prefixHits p D k =
      p.R k ∩ (⋂ j : Fin K, ⋂ (_ : j.val < k), p.R k ∩ p.drawIn j.val (D j)) := by
    ext ω
    simp only [Set.mem_inter_iff, prefixHits, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h => ⟨h.1, fun j hj => ⟨h.1, h.2.2 j hj⟩⟩,
      fun h => ⟨h.1, ((v.record ω).drawn k h.1).2.1, fun j hj => (h.2 j hj).2⟩⟩
  rw [heq]
  refine (v.willDraw k).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_)
  exact v.past k j.val hj {a | ∃ x ∈ D j, a = some x}

/-- The denominator counts every possible draw, even a target abandoned immediately. -/
private theorem ratio_bound (F D : Finset (Cell n)) (hn : 0 < n)
    (hF : n ^ 2 ≤ 4 * F.card) (hD : 8 * D.card ≤ n ^ 2) :
    ‖((F ∩ D).card : ℝ) / F.card‖ ≤ 1 / 2 := by
  have hI : (F ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
  have hn2 : 0 < n ^ 2 := pow_pos hn _
  have hpos : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hpos (by norm_num), one_mul]
  exact_mod_cast (show (F ∩ D).card * 2 ≤ F.card by omega)

variable [IsProbabilityMeasure μ]

/-- Apply uniformity on the branches actually drawing after a successful prefix,
without conditioning on any decision made after seeing the new target. -/
private theorem prefix_step (v : Valid μ p) (h : Params n K δ) (D : Fin K → Finset (Cell n))
    {k : ℕ} (hk : k < K) (hD : 8 * (D ⟨k, hk⟩).card ≤ n ^ 2)
    (H : Set Ω) (hH : MeasurableSet[p.I] H) :
    μ.real (H ∩ prefixHits p D (k + 1)) ≤ (1 / 2 : ℝ) * μ.real (H ∩ prefixHits p D k) := by
  let G := H ∩ (p.R k ∩ prefixHits p D k)
  have hm : MeasurableSet[p.pre k] H := v.initial_le k H hH
  have hg : MeasurableSet[p.pre k] G := hm.inter (v.measurable_before D k)
  have hs : G ⊆ p.R k := fun _ hω => hω.2.1
  let j : Fin K := ⟨k, hk⟩
  have hi : H ∩ prefixHits p D (k + 1) ⊆ G ∩ p.drawIn k (D j) := by
    rintro ω ⟨hω, hc, hd⟩
    have hr := ((v.record ω).reached k hc).1
    exact ⟨⟨hω, hr, Nat.le_of_succ_le hc, fun i hlt => hd i (Nat.lt_succ_of_lt hlt)⟩,
      hd j (Nat.lt_succ_self k)⟩
  calc
    μ.real (H ∩ prefixHits p D (k + 1))
        ≤ μ.real (G ∩ p.drawIn k (D j)) := measureReal_mono hi
    _ = ∫ ω in G, (((p.F k ω ∩ D j).card : ℝ) / (p.F k ω).card) ∂μ :=
      v.uniform k hk G hg hs (D j)
    _ ≤ (1 / 2 : ℝ) * μ.real G := by
      refine (Real.le_norm_self _).trans
        (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ G) fun ω hω => ?_)
      exact ratio_bound _ _ h.n_pos ((v.record ω).drawn k (hs hω)).2.2.2.1 hD
    _ ≤ (1 / 2 : ℝ) * μ.real (H ∩ prefixHits p D k) :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun _ hω => ⟨hω.1, hω.2.2⟩) (by norm_num)

theorem hits_bound (v : Valid μ p) (h : Params n K δ) (D : Fin K → Finset (Cell n))
    (hD : ∀ j, 8 * (D j).card ≤ n ^ 2) (H : Set Ω) (hH : MeasurableSet[p.I] H) :
    μ.real (H ∩ p.hits D) ≤ (1 / 2 : ℝ) ^ K * μ.real H := by
  have hprefix : ∀ k, k ≤ K →
      μ.real (H ∩ prefixHits p D k) ≤ (1 / 2 : ℝ) ^ k * μ.real H := by
    intro k hk
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact measureReal_mono Set.inter_subset_left
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (v.prefix_step h D hk (hD _) H hH).trans
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by norm_num))
  refine le_trans (measureReal_mono ?_) (hprefix K le_rfl)
  rintro ω ⟨hω, hc, hd⟩
  exact ⟨hω, hc.ge, fun j _ => hd j⟩

end Valid

end
end Cutoff
