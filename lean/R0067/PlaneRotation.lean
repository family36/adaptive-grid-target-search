import R0067.PlaneBase
import LeanPool.PlanarSeparator.Kasteleyn.Plane.Map
import Mathlib.Tactic.FinCases

/-!
Directions 0, 1, 2, 3 are east, north, west, south. The rotation at a
compressed vertex skips all unused directions. Its transitivity is proved
by moving one slot at a time around the four positions.
-/

namespace R0067.Plane

open Kasteleyn Function

noncomputable section

abbrev Dir := Fin 4

def inc (i : Dir) : Dir := i + 1

theorem inc4 (i : Dir) : inc (inc (inc (inc i))) = i := by
  revert i
  decide

theorem inc_reaches (i j : Dir) : ∃ n : ℕ, inc^[n] i = j := by
  have aux : ∀ a b : Dir, a = b ∨ inc a = b ∨ inc (inc a) = b ∨ inc (inc (inc a)) = b := by
    decide
  rcases aux i j with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

open Classical in
def turn (S : Dir → Prop) (i : Dir) : Dir :=
  if S (inc i) then inc i
  else if S (inc (inc i)) then inc (inc i)
  else if S (inc (inc (inc i))) then inc (inc (inc i))
  else i

theorem turn_mem {S : Dir → Prop} {i : Dir} (hi : S i) : S (turn S i) := by
  unfold turn
  split_ifs <;> assumption

theorem turn_skip {S : Dir → Prop} (hn : ∃ i, S i)
    (i : Dir) (h : ¬ S (inc i)) : turn S (inc i) = turn S i := by
  classical
  have h0 : S i ∨ S (inc i) ∨ S (inc (inc i)) ∨ S (inc (inc (inc i))) := by
    obtain ⟨j, hj⟩ := hn
    have aux : ∀ a b : Dir, a = b ∨ inc a = b ∨ inc (inc a) = b ∨ inc (inc (inc a)) = b := by
      decide
    rcases aux i j with rfl | rfl | rfl | rfl
    · exact .inl hj
    · exact .inr (.inl hj)
    · exact .inr (.inr (.inl hj))
    · exact .inr (.inr (.inr hj))
  unfold turn
  rw [inc4, ite_eq_right h]
  split_ifs <;> first | rfl | tauto

theorem turn_reaches {S : Dir → Prop} (i j : Dir) (hj : S j) :
    ∃ n : ℕ, (turn S)^[n+1] i = j := by
  have hstep (k : Dir) : ∃ n : ℕ, (turn S)^[n+1] i = turn S k := by
    obtain ⟨m, rfl⟩ := inc_reaches i k
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      rw [Function.iterate_succ_apply']
      by_cases h : S (inc (inc^[m] i))
      · refine ⟨n+1, ?_⟩
        rw [Function.iterate_succ_apply', hn]
        have ht : turn S (inc^[m] i) = inc (inc^[m] i) := by unfold turn; rw [ite_eq_left h]
        rw [ht]
      · exact ⟨n, hn.trans (turn_skip ⟨j, hj⟩ _ h).symm⟩
  have h := hstep (inc (inc (inc j)))
  have he : turn S (inc (inc (inc j))) = j := by unfold turn; rw [inc4, ite_eq_left hj]
  rwa [he] at h

/-- At an unused direction the two incident unit squares have equal values. -/
theorem turn_value {α : Type*} (S : Dir → Prop) (q : Dir → α)
    (h : ∀ i, ¬ S i → q (inc i) = q i) (i : Dir) : q (turn S i) = q (inc i) := by
  unfold turn
  split
  · rfl
  next h1 =>
    split
    · exact h _ h1
    next h2 =>
      split
      · exact (h _ h2).trans (h _ h1)
      next h3 =>
        have ht := (h _ h3).trans ((h _ h2).trans (h _ h1))
        rwa [inc4] at ht

theorem turn_pair {S : Dir → Prop} {i j : Dir} (hi : S i) (hj : S j)
    (hne : i ≠ j) (h : ∀ k, S k → k = i ∨ k = j) : turn S i = j := by
  rcases h _ (turn_mem hi) with ht | ht
  · obtain ⟨n, hn⟩ := turn_reaches i j hj
    exact (hne ((Function.iterate_fixed ht (n+1)).symm.trans hn)).elim
  · exact ht

variable {V : Type*} {G : SimpleGraph V}

def occupied (dir : G.Dart → Dir) (v : V) (i : Dir) : Prop :=
  ∃ d : G.Dart, d.fst = v ∧ dir d = i

theorem exists_rotation [Fintype V] [DecidableRel G.Adj] (dir : G.Dart → Dir)
    (hinj : ∀ d e : G.Dart, d.fst = e.fst → dir d = dir e → d = e) :
    ∃ R : RotationSystem G, ∀ d, dir (R.rot d) = turn (occupied dir d.fst) (dir d) := by
  classical
  have ht (d : G.Dart) : occupied dir d.fst (turn (occupied dir d.fst) (dir d)) :=
    turn_mem (S := occupied dir d.fst) ⟨d, rfl, rfl⟩
  unfold occupied at ht
  choose f hf hg using ht
  have hp (d : G.Dart) (n : ℕ) :
      (f^[n] d).fst = d.fst ∧ dir (f^[n] d) = (turn (occupied dir d.fst))^[n] (dir d) := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, hg, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have reach (d e : G.Dart) (h : d.fst = e.fst) : ∃ n : ℕ, f^[n+1] d = e := by
    obtain ⟨n, hn⟩ := turn_reaches (S := occupied dir d.fst) (dir d) (dir e) ⟨e, h.symm, rfl⟩
    exact ⟨n, hinj _ _ ((hp d _).1.trans h) ((hp d _).2.trans hn)⟩
  have hsurj : Surjective f := by
    intro d
    obtain ⟨n, hn⟩ := reach d d rfl
    exact ⟨f^[n] d, by rwa [Function.iterate_succ_apply'] at hn⟩
  let r := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
  refine ⟨⟨r, hf, ?_⟩, hg⟩
  intro d e h
  obtain ⟨n, hn⟩ := reach d e h
  exact ⟨(↑(n+1 : ℕ) : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hn⟩

end
end R0067.Plane

#print axioms R0067.Plane.exists_rotation
