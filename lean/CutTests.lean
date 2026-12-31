import CutSpec
import Mathlib.Probability.Distributions.Uniform

/-!
# Boundary checks for the stopped process

These are tests of the process rules, independent of the large-board hypotheses.
On a 2 × 2 board start at O and draw uniformly from E, S and X.

    O E
    S X

Abandon X immediately. After E draw S, after S draw X, and in both cases step
to X. The deadline is the end of that second move. Only the S branch completes.

The first draw identifies the outcome. Before it the information is trivial.
After it all events are measurable and any second draw is from a singleton.
-/

open R0067 MeasureTheory

namespace Cutoff.Tests

noncomputable section

inductive Outcome where
  | abandon | interrupt | finish
  deriving DecidableEq

open Outcome

instance : MeasurableSpace Outcome := ⊤

def O : Cell 2 := (0, 0)
def E : Cell 2 := (1, 0)
def S : Cell 2 := (0, 1)
def X : Cell 2 := (1, 1)

def branches : Finset Outcome := {abandon, interrupt, finish}

def first : Outcome → Cell 2
  | abandon => X
  | interrupt => E
  | finish => S

def p : Process Outcome 2 2 where
  I := ⊥
  pre
    | 0 => ⊥
    | _ + 1 => ⊤
  disclosed := fun _ => ⊥
  B := fun _ => ∅
  start := fun _ => O
  σ
    | abandon => 0
    | interrupt => 1
    | finish => 2
  P
    | 0, _ => [O]
    | 1, interrupt => [O, E]
    | 1, finish => [O, S]
    | 2, finish => [O, S, X]
    | _, _ => []
  Q
    | abandon => [O]
    | interrupt => [O, E, X]
    | finish => [O, S, X]
  R
    | 0 => Set.univ
    | 1 => {interrupt, finish}
    | _ + 2 => ∅
  F
    | 0, _ => branches.image first
    | 1, interrupt => {S}
    | 1, finish => {X}
    | _, _ => ∅
  a
    | 0, ω => some (first ω)
    | 1, interrupt => some S
    | 1, finish => some X
    | _, _ => none

def μ : Measure Outcome := Measure.uniformOfFinset branches

instance probability : IsProbabilityMeasure μ := by
  constructor
  have h : branches.card = 3 := by decide
  simp [μ, Measure.uniformOfFinset_apply, h]
  exact ENNReal.div_self (by norm_num) (by simp)

theorem branch_mass (ω : Outcome) : μ.real {ω} = 1 / 3 := by
  have h : branches.card = 3 := by decide
  have ha : ω ∈ branches := by cases ω <;> decide
  simp [μ, measureReal_def, Measure.uniformOfFinset_apply_singleton, h, ha, one_div]

/-- A witness path exists even for the two draws ultimately left unfilled. -/
theorem reachable (ω : Outcome) (k : ℕ) (x : Cell 2)
    (h : p.a k ω = some x) : p.CanReach k ω x := by
  match k, ω with
  | 0, abandon =>
    obtain rfl : X = x := Option.some.inj h
    refine ⟨O, rfl, Relation.ReflTransGen.tail (b := E)
      (Relation.ReflTransGen.single ?_) ?_⟩ <;> exact ⟨by decide, by decide, rfl⟩
  | 0, interrupt =>
    obtain rfl : E = x := Option.some.inj h
    exact ⟨O, rfl, Relation.ReflTransGen.single ⟨by decide, by decide, rfl⟩⟩
  | 0, finish =>
    obtain rfl : S = x := Option.some.inj h
    exact ⟨O, rfl, Relation.ReflTransGen.single ⟨by decide, by decide, rfl⟩⟩
  | 1, interrupt =>
    obtain rfl : S = x := Option.some.inj h
    refine ⟨E, rfl, Relation.ReflTransGen.tail (b := X)
      (Relation.ReflTransGen.single ?_) ?_⟩ <;> exact ⟨by decide, by decide, rfl⟩
  | 1, finish =>
    obtain rfl : X = x := Option.some.inj h
    exact ⟨S, rfl, Relation.ReflTransGen.single ⟨by decide, by decide, rfl⟩⟩
  | 1, abandon | _ + 2, _ => contradiction

theorem not_M : ¬p.IsM := by
  intro h
  obtain ⟨_, x, hx, hno⟩ := h abandon (by decide)
  exact hno (reachable _ _ _ hx)

theorem record (ω : Outcome) : p.Record ω where
  size := by simp [p]
  count := by cases ω <;> decide
  initial := rfl
  missing := by
    intro k h
    match k, ω with
    | 0, _ => exact False.elim (Nat.not_lt_zero _ h)
    | 1, abandon | 2, interrupt | 2, abandon | _ + 3, _ => rfl
    | 1, interrupt | 1, finish | 2, finish => simp [p] at h
  simple := by cases ω <;> decide
  chain := by
    cases ω
    · exact .singleton _
    · exact .cons_cons rfl (.cons_cons rfl (.singleton _))
    · exact .cons_cons rfl (.cons_cons rfl (.singleton _))
  clear := fun _ _ => Finset.notMem_empty _
  prefixAtStop := by
    cases ω
    · exact ⟨[], rfl⟩
    · exact ⟨[X], rfl⟩
    · exact ⟨[], rfl⟩
  reached := by
    intro k h
    match k, ω with
    | 0, interrupt => exact ⟨Set.mem_univ _, E, [], rfl, rfl⟩
    | 0, finish => exact ⟨Set.mem_univ _, S, [], rfl, rfl⟩
    | 1, finish => exact ⟨by simp [p], X, [], rfl, rfl⟩
    | 0, abandon | 1, abandon | 1, interrupt => simp [p] at h
    | _ + 2, ω => cases ω <;> simp [p] at h
  drawn := by
    intro k h
    match k, ω with
    | 0, abandon | 0, interrupt | 0, finish | 1, interrupt | 1, finish => decide
    | 1, abandon | _ + 2, _ => simp [p] at h
  absent := by
    intro k h
    match k, ω with
    | 0, _ | 1, interrupt | 1, finish => simp [p] at h
    | 1, abandon | _ + 2, _ => exact ⟨rfl, rfl⟩
  blocked := fun k x h hno => (hno (reachable ω k x h)).elim
  pending := by
    intro x h
    cases ω <;> simp [p, first] at h
    · subst x; decide
    · subst x; decide
  stoppedBefore := by cases ω <;> simp [p]
  finished := by cases ω <;> simp [p]

private theorem first_inj : Function.Injective first := by
  intro u v huv
  cases u <;> cases v <;> first | rfl | contradiction

private theorem first_mass (D : Finset (Cell 2)) :
    μ.real (p.drawIn 0 D) = ((branches.image first ∩ D).card : ℝ) /
      (branches.image first).card := by
  classical
  have eq : branches.image first ∩ D =
      (branches.filter fun ω => ω ∈ p.drawIn 0 D).image first := by
    ext x
    simp [Process.drawIn, p, and_assoc]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h⟩
      exact ⟨a, ha, h, rfl⟩
    · rintro ⟨a, ha, h, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, h⟩
  rw [measureReal_def, μ, Measure.uniformOfFinset_apply, eq,
    Finset.card_image_of_injective _ first_inj, Finset.card_image_of_injective _ first_inj]
  simp

private theorem second_ratio (D : Finset (Cell 2)) :
    (fun ω => ((p.F 1 ω ∩ D).card : ℝ) / (p.F 1 ω).card) =
      (p.drawIn 1 D).indicator (fun _ => (1 : ℝ)) := by
  classical
  funext ω
  rw [Set.indicator_apply]
  have draw (x : Cell 2) (ha : p.a 1 ω = some x) : ω ∈ p.drawIn 1 D ↔ x ∈ D := by
    constructor
    · rintro ⟨y, hy, h⟩
      obtain rfl : x = y := Option.some.inj (ha.symm.trans h)
      exact hy
    · exact fun hx => ⟨x, hx, ha⟩
  cases ω
  · simp [p, Process.drawIn]
  · rw [if_congr (draw S rfl) rfl rfl]
    by_cases h : S ∈ D <;> simp [p, h]
  · rw [if_congr (draw X rfl) rfl rfl]
    by_cases h : X ∈ D <;> simp [p, h]

theorem valid : Valid μ p where
  record := record
  initial_le := fun _ => bot_le
  pre_le := fun _ => le_top
  increasing := by
    intro i j hij
    cases i
    · exact bot_le
    · cases j
      · omega
      · exact le_top
  randomness := fun _ => bot_le
  obstacle := measurable_const
  start := measurable_const
  count := fun _ _ => MeasurableSpace.measurableSet_top
  prefixes := fun _ => fun _ _ => MeasurableSpace.measurableSet_top
  walk := fun _ _ => MeasurableSpace.measurableSet_top
  draws := fun _ => fun _ _ => MeasurableSpace.measurableSet_top
  willDraw := by
    rintro (_|k)
    · exact MeasurableSet.univ
    · exact MeasurableSpace.measurableSet_top
  choice := by
    rintro (_|k)
    · exact measurable_const
    · exact fun _ _ => MeasurableSpace.measurableSet_top
  history := by
    rintro (_|k) i hi s
    · obtain rfl : i = 0 := by omega
      by_cases h : [O] ∈ s <;> simp [p, Set.preimage, h]
    · exact MeasurableSpace.measurableSet_top
  past := by
    rintro (_|k) i hi s
    · omega
    · exact MeasurableSpace.measurableSet_top
  uniform := by
    intro k hk H hH _ D
    match k with
    | 0 =>
      rcases MeasurableSpace.measurableSet_bot_iff.mp hH with rfl | rfl
      · simp
      · rw [Set.univ_inter, first_mass]
        change _ = ∫ _ in Set.univ, (((branches.image first ∩ D).card : ℝ) /
          (branches.image first).card) ∂μ
        rw [setIntegral_const, probReal_univ, one_smul]
    | 1 =>
      rw [second_ratio, setIntegral_indicator MeasurableSet.of_discrete, setIntegral_const]
      simp
    | _ + 2 => omega

/-- Even if a cutoff takes effect on this move, a visited target cannot be pending. -/
theorem hit_counted {Ω : Type*} {n K : ℕ} {q : Process Ω n K} {ω : Ω}
    (hr : q.Record ω) {k : ℕ} {x : Cell n}
    (ha : q.a k ω = some x) (hx : x ∈ q.Q ω) : k < q.σ ω := by
  have hd : ω ∈ q.R k := by
    by_contra habs
    rw [(hr.absent k habs).2] at ha
    contradiction
  refine lt_of_le_of_ne (hr.drawn k hd).2.1 ?_
  intro he
  subst k
  exact hr.pending x ha hx

/-- No step is taken after the unfavorable first draw. -/
theorem immediate :
    abandon ∈ p.R 0 ∧ p.a 0 abandon = some X ∧ p.CanReach 0 abandon X ∧
    p.σ abandon = 0 ∧ p.Q abandon = [O] ∧ p.a 1 abandon = none :=
  ⟨Set.mem_univ _, rfl, reachable _ _ _ rfl, rfl, rfl, rfl⟩

/-- Observing the first target X has positive probability, but demanding a
subsequent hit removes that entire mass. -/
theorem abandoned_mass :
    μ.real (p.drawIn 0 {X}) = 1 / 3 ∧
    μ.real (p.drawIn 0 {X} ∩ {ω | 0 < p.σ ω}) = 0 := by
  have he : p.drawIn 0 {X} = {abandon} := by
    ext ω
    simp only [Process.drawIn, Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left,
      Set.mem_singleton_iff]
    cases ω <;> decide
  rw [he]
  refine ⟨branch_mass _, ?_⟩
  simp [p]

/-- Both branches really draw again and choose different sets after distinct first hits. -/
theorem adaptive :
    interrupt ∈ p.R 1 ∧ finish ∈ p.R 1 ∧
    p.a 0 interrupt ≠ p.a 0 finish ∧ p.P 1 interrupt ≠ p.P 1 finish ∧
    p.F 1 interrupt = {S} ∧ p.F 1 finish = {X} ∧ p.F 1 interrupt ≠ p.F 1 finish :=
  ⟨by simp [p], by simp [p], by decide, by decide, rfl, rfl, by decide⟩

/-- One move towards S was made, but there is no second hit or second hit time. -/
theorem in_motion :
    p.a 1 interrupt = some S ∧ p.CanReach 1 interrupt S ∧
    p.Q interrupt = [O, E, X] ∧ p.σ interrupt = 1 ∧ p.P 2 interrupt = [] ∧
    p.lastTime interrupt = 1 ∧ (p.Q interrupt).length - 1 = 2 :=
  ⟨rfl, reachable _ _ _ rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same two-move deadline counts the last hit on the other branch. -/
theorem deadline :
    p.a 1 finish = some X ∧ p.Q finish = [O, S, X] ∧
    p.σ finish = 2 ∧ p.lastTime finish = 2 ∧ (p.Q finish).length - 1 = 2 := by
  have counted : 1 < p.σ finish :=
    hit_counted (record finish) (x := X) rfl (by decide)
  exact ⟨rfl, rfl, le_antisymm (record finish).count counted, rfl, rfl⟩

/-- Equality never contributes to the short event, even on a completed path.
This statement applies at arbitrary parameters, including every admissible choice. -/
theorem threshold {Ω : Type*} {n K : ℕ} {q : Process Ω n K} {ω : Ω} {δ : ℝ}
    (h : (q.lastTime ω : ℝ) = limit n K δ) :
    ω ∉ q.short δ ∧ limit n K δ ≤ (q.lastTime ω : ℝ) :=
  ⟨fun hs => (ne_of_lt hs.2) h, h.ge⟩

/-- Only a completed path may contribute, even when the threshold exceeds both
unfinished last-hit times. -/
theorem short_iff (δ : ℝ) (ω : Outcome) :
    ω ∈ p.short δ ↔ ω = finish ∧ 2 < limit 2 2 δ := by
  cases ω
  · simp [Process.short, p]
  · simp [Process.short, p]
  · change (2 = (2 : ℕ) ∧ ((2 : ℕ) : ℝ) < limit 2 2 δ) ↔ _
    simp

/-- A concrete equality check on the tiny board. The test exponent δ = 51
makes L exactly 2 here. It is outside the large-board theorem's hypotheses. -/
theorem exact_threshold :
    (p.lastTime finish : ℝ) = limit 2 2 51 ∧ finish ∉ p.short 51 := by
  have h : (p.lastTime finish : ℝ) = limit 2 2 51 := by
    rw [deadline.2.2.2.1]
    norm_num [limit, Real.rpow_ofNat]
  exact ⟨h, (threshold h).1⟩

end
end Cutoff.Tests

#print axioms Cutoff.Tests.probability
#print axioms Cutoff.Tests.branch_mass
#print axioms Cutoff.Tests.record
#print axioms Cutoff.Tests.valid
#print axioms Cutoff.Tests.reachable
#print axioms Cutoff.Tests.not_M
#print axioms Cutoff.Tests.hit_counted
#print axioms Cutoff.Tests.immediate
#print axioms Cutoff.Tests.abandoned_mass
#print axioms Cutoff.Tests.adaptive
#print axioms Cutoff.Tests.in_motion
#print axioms Cutoff.Tests.deadline
#print axioms Cutoff.Tests.threshold
#print axioms Cutoff.Tests.short_iff
#print axioms Cutoff.Tests.exact_threshold
