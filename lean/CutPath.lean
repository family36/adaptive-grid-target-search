import CutSpec

/-! Extract the ordered targets of a completed walk without extending stopped records. -/

open R0067
namespace Cutoff
universe u
variable {Ω : Type u} {n K : ℕ} {p : Process Ω n K} {δ : ℝ}

/-- At any actual arrival the ordered targets form a sublist after the start. -/
theorem Process.Record.ordered {ω : Ω} (r : p.Record ω)
    {k : ℕ} (hk : k ≤ p.σ ω) (xs : Fin k → Cell n)
    (ha : ∀ j : Fin k, p.a j.val ω = some (xs j)) :
    ∃ q, p.P k ω = p.start ω :: q ∧ (List.ofFn xs).Sublist q := by
  induction k with
  | zero => exact ⟨[], r.initial, by simp⟩
  | succ k ih =>
    obtain ⟨_, x, u, hdraw, hpath⟩ := r.reached k hk
    have hx : x = xs (Fin.last k) := Option.some.inj (hdraw.symm.trans (ha (Fin.last k)))
    obtain ⟨q, hp, hsub⟩ := ih (Nat.le_of_succ_le hk) (fun i => xs i.castSucc)
      (fun i => ha i.castSucc)
    refine ⟨q ++ (u ++ [x]), ?_, ?_⟩
    · rw [hpath, hp, List.cons_append]
    · rw [List.ofFn_succ_last, ← hx]
      exact hsub.append (List.singleton_sublist.mpr (by simp))

/-- The path at K hits has exactly the edge time in the strict event. -/
theorem Process.Record.complete {ω : Ω} (r : p.Record ω) (ho : ω ∈ p.short δ) :
    ∃ (q : List (Cell n)) (xs : Fin K → Cell n), p.Q ω = p.start ω :: q ∧
      (q.length : ℝ) < limit n K δ ∧ (List.ofFn xs).Sublist q ∧
      ∀ j : Fin K, p.a j.val ω = some (xs j) := by
  obtain ⟨hσ, htime⟩ := ho
  have hdraw : ∀ j : Fin K, ∃ x, p.a j.val ω = some x := by
    intro j
    obtain ⟨_, x, _, hx, _⟩ := r.reached j.val (hσ.symm ▸ j.isLt)
    exact ⟨x, hx⟩
  choose xs hxs using hdraw
  obtain ⟨q, hp, hsub⟩ := r.ordered (le_of_eq hσ.symm) xs hxs
  refine ⟨q, xs, (r.finished hσ).trans hp, ?_, hsub, hxs⟩
  simpa only [Process.lastTime, Process.time, hσ, hp, List.length_cons,
    Nat.add_sub_cancel] using htime

end Cutoff
