import CutSpec
import Mathlib.MeasureTheory.Measure.Count

/-!
# Witnesses for the input conditions

One corner and its two neighbours suffice for every admissible board. Both examples
start at that corner, with the neighbours removed. In the first example the process
stops without drawing. In the second it draws once, uniformly from all remaining
cells, every one of which is inaccessible. The same probability space works for both.
-/

open R0067 MeasureTheory
open scoped ENNReal
namespace Cutoff.Examples
noncomputable section

/-- The lower endpoints for the board and target counts work even at the largest δ. -/
theorem params : Params (2 ^ 64) (2 ^ 56) (1 / 2) := by
  refine ⟨by norm_num, even_two.pow_of_ne_zero (by decide), by norm_num,
    by norm_num, le_rfl, le_rfl, ?_⟩
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity)]
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show (1 : ℝ) + 1 / 2 ≤ (↑(2 : ℕ) : ℝ) by norm_num)).trans ?_
  rw [Real.rpow_natCast]
  norm_num

variable {n K : ℕ}
variable (U : Finset (Cell n))

/-- Normalized counting measure on the actual target set. -/
private def law : Measure ↥U :=
  (U.card : ℝ≥0∞)⁻¹ • Measure.count

private theorem law_prob (h : 0 < U.card) : IsProbabilityMeasure (law U) := by
  constructor
  rw [law, smul_apply, smul_eq_mul, ← Finset.coe_attach U,
    Measure.count_apply_finset, Finset.card_attach]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

private theorem law_hit (D : Finset (Cell n)) :
    (law U).real {ω | ω.val ∈ D} = ((U ∩ D).card : ℝ) / U.card := by
  have event : {ω : ↥U | ω.val ∈ D} = ↑(U.attach.filter fun ω => ω.val ∈ D) := by
    ext ω
    simp
  rw [event, law, Measure.real, smul_apply, smul_eq_mul, Measure.count_apply_finset,
    Finset.filter_attach (fun x => x ∈ D), Finset.card_map, Finset.card_attach,
    Finset.filter_mem_eq_inter, mul_comm, ← div_eq_mul_inv, ENNReal.toReal_div]
  simp

private theorem corner (hn : 16 ≤ n ^ 2) :
    ∃ (s : Cell n) (B : Finset (Cell n)), s ∉ B ∧ B.card ≤ 2 ∧
      ∀ x, Adj s x → x ∈ B := by
  have hn' : 1 < n := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc 2
    omega
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, hn'⟩
  refine ⟨(z, z), {(z, o), (o, z)}, by simp [z, o, Fin.ext_iff], ?_, ?_⟩
  · simpa using Finset.card_insert_le (z, o) {(o, z)}
  · rintro ⟨x, y⟩ hx
    simp [z, Adj, Nat.dist_zero_left] at hx
    simp [z, o, Fin.ext_iff]
    omega

/-- The flag chooses whether to draw at stage zero. All later stages have no draw. -/
private def stopped (K : ℕ) (s : Cell n) (B U : Finset (Cell n)) (draw : Bool) :
    Process ↥U n K where
  I := ⊥
  pre _ := ⊥
  disclosed _ := ⊥
  B _ := B
  start _ := s
  σ _ := 0
  P k _ := if k = 0 then [s] else []
  Q _ := [s]
  R k := {_ω | draw = true ∧ k = 0}
  F k _ := if draw = true ∧ k = 0 then U else ∅
  a k ω := if draw = true ∧ k = 0 then some ω.val else none

variable {s : Cell n} {B U : Finset (Cell n)}

private theorem ne_start (hu : U = Finset.univ \ (B ∪ {s})) (ω : ↥U) : ω.val ≠ s := by
  have hm := Finset.mem_of_subset hu.le ω.property
  simp at hm
  exact hm.1

private theorem record (draw : Bool) (hn : 8 * B.card ≤ n ^ 2) (hK : 0 < K)
    (hs : s ∉ B) (hu : U = Finset.univ \ (B ∪ {s})) (hc : n ^ 2 ≤ 4 * U.card)
    (ω : ↥U) : (stopped K s B U draw).Record ω := by
  refine ⟨hn, Nat.zero_le _, rfl, ?_, by simp [stopped], by simp [stopped],
    ?_, by simp [stopped], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    change 0 < k at hk
    simp [stopped, Nat.ne_of_gt hk]
  · simpa [stopped] using hs
  · intro k hk
    exact (Nat.not_lt_zero k hk).elim
  · rintro k ⟨hd, h0⟩
    subst k
    refine ⟨hK, le_rfl, ?_, ?_, ω.val, ?_, ?_⟩
    · simp [stopped, Process.freeAt, hd, hu]
    · simpa [stopped, hd] using hc
    · simp [stopped, hd]
    · simp [stopped, hd]
  · intro k hk
    change ¬(draw = true ∧ k = 0) at hk
    simp [stopped, hk]
  · intro k x hx _
    change (if draw = true ∧ k = 0 then some ω.val else none) = some x at hx
    split at hx
    · next h => simp [stopped, h.2]
    · contradiction
  · intro x hx
    change (if draw = true ∧ (0 : ℕ) = 0 then some ω.val else none) = some x at hx
    split at hx
    · cases hx
      simpa [stopped] using ne_start hu ω
    · contradiction
  · intros
    rfl
  · intro hk
    exact (hK.ne hk).elim

/-- Any nontrivial route out of the corner would have a forbidden first step. -/
private theorem blocked (K : ℕ) (hu : U = Finset.univ \ (B ∪ {s}))
    (hb : ∀ x, Adj s x → x ∈ B) : (stopped K s B U true).IsM := by
  intro ω _
  refine ⟨⟨rfl, rfl⟩, ω.val, rfl, ?_⟩
  rintro ⟨c, hc, path⟩
  change some s = some c at hc
  cases hc
  rcases path.cases_head with he | ⟨z, ⟨_, hz, ha⟩, _⟩
  · exact ne_start hu ω he.symm
  · have hzB := hb z ha
    simp [stopped, Process.freeAt, hzB] at hz
    subst z
    simp [Adj] at ha

private theorem valid (draw : Bool) (hn : 8 * B.card ≤ n ^ 2) (hK : 0 < K)
    (hs : s ∉ B) (hu : U = Finset.univ \ (B ∪ {s})) (hc : n ^ 2 ≤ 4 * U.card)
    (hp : 0 < U.card) : Valid (law U) (stopped K s B U draw) := by
  have will (k : ℕ) : MeasurableSet[⊥] ((stopped K s B U draw).R k) := by
    by_cases hk : draw = true ∧ k = 0 <;> simp [stopped, hk]
  refine ⟨record draw hn hK hs hu hc, fun _ => le_rfl, fun _ => bot_le,
    monotone_const, fun _ => le_rfl, measurable_const, measurable_const,
    measurable_const, fun _ => measurable_const, measurable_const,
    fun _ {_} _ => (Set.toFinite _).measurableSet, will, fun _ => measurable_const, ?_, ?_, ?_⟩
  · intro k i _ A
    exact (will k).inter (measurable_const (MeasurableSpace.measurableSet_top (s := A)))
  · intro k i hi A
    have hk : k ≠ 0 := by omega
    simp [stopped, hk]
  · intro k _ H hH hsub D
    rcases MeasurableSpace.measurableSet_bot_iff.mp hH with rfl | rfl
    · simp
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
    obtain ⟨hd, h0⟩ := hsub (Set.mem_univ ⟨x, hx⟩)
    have : IsProbabilityMeasure (law U) := law_prob U hp
    simp [stopped, Process.drawIn, hd, h0, integral_const, law_hit]

/-- For every admissible triple the cutoff rules allow stopping before the first
draw, while model M can be realized by a first draw blocked with certainty. -/
theorem inputs {δ : ℝ} (h : Params n K δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ p q : Process Ω n K,
        Valid μ p ∧ (∀ k, p.R k = ∅) ∧ ¬p.IsM ∧
        Valid μ q ∧ q.IsM ∧ q.R 0 = Set.univ ∧ (∀ ω, q.σ ω = 0) := by
  have hn : 16 ≤ n ^ 2 := le_trans (by norm_num : 16 ≤ 2 ^ 128) h.n_large
  have hK : 0 < K := lt_of_lt_of_le (by norm_num : 0 < 2 ^ 56) h.K_large
  obtain ⟨s, B, hs, hb, ha⟩ := corner hn
  let U := Finset.univ \ (B ∪ {s})
  have hsB : 8 * B.card ≤ n ^ 2 := by omega
  have hc : n ^ 2 ≤ 4 * U.card := by
    have hcard : (Finset.univ : Finset (Cell n)).card = n ^ 2 := by
      simp [Cell, sq]
    have hsize := Finset.card_union_le B {s}
    rw [Finset.card_singleton] at hsize
    unfold U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
    omega
  have hp : 0 < U.card := by omega
  refine ⟨↥U, inferInstance, law U, law_prob U hp,
    stopped K s B U false, stopped K s B U true, valid false hsB hK hs rfl hc hp,
    ?_, ?_, valid true hsB hK hs rfl hc hp, blocked K rfl ha, ?_, fun _ => rfl⟩
  · simp [stopped]
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
    intro hm
    exact Bool.false_ne_true (hm ⟨x, hx⟩ hK).1.1
  · simp [stopped]

/-- In particular there is a valid model M at the stated numerical parameters. -/
theorem sampleM :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ p : Process Ω (2 ^ 64) (2 ^ 56), Valid μ p ∧ p.IsM := by
  obtain ⟨Ω, m, μ, hμ, _, p, _, _, _, hp, hm, _⟩ := inputs params
  exact ⟨Ω, m, μ, hμ, p, hp, hm⟩

end
end Cutoff.Examples
