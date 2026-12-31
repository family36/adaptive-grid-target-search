import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.List.Nodup

/-! Walks within a closed interval of a vertex chain. -/

namespace R0067

variable {V : Type*} {G : SimpleGraph V} {l : List V}

/-- Both endpoints are included when recording the supporting indices. -/
theorem walk_between_indices (hchain : l.IsChain G.Adj) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length) (hle : i ≤ j) :
    ∃ p : G.Walk l[i] l[j], ∀ z ∈ p.support,
      ∃ t, ∃ ht : t < l.length, i ≤ t ∧ t ≤ j ∧ l[t] = z := by
  induction j, hle using Nat.le_induction with
  | base =>
    refine ⟨.nil, ?_⟩
    intro z hz
    exact ⟨i, hi, le_rfl, le_rfl, (SimpleGraph.Walk.mem_support_nil_iff.mp hz).symm⟩
  | succ j hle ih =>
    have hj' : j < l.length := by omega
    obtain ⟨p, hp⟩ := ih hj'
    refine ⟨p.append (.cons (hchain.getElem j hj) .nil), ?_⟩
    intro z hz
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h | h
    · obtain ⟨t, ht, hlo, hhi, heq⟩ := hp z h
      exact ⟨t, ht, hlo, by omega, heq⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ⟨j, hj', hle, by omega, h.symm⟩
      · exact ⟨j + 1, hj, by omega, le_rfl, h.symm⟩

/-- Two vertices on a chain are joined using vertices of that chain. -/
theorem walk_of_isChain (hchain : l.IsChain G.Adj) (x y : V) (hx : x ∈ l) (hy : y ∈ l) :
    ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rcases le_total i j with h | h
  · obtain ⟨p, hp⟩ := walk_between_indices hchain i j hi hj h
    refine ⟨p, fun z hz => ?_⟩
    obtain ⟨t, ht, _, _, heq⟩ := hp z hz
    exact List.mem_iff_getElem.mpr ⟨t, ht, heq⟩
  · obtain ⟨p, hp⟩ := walk_between_indices hchain j i hj hi h
    refine ⟨p.reverse, fun z hz => ?_⟩
    obtain ⟨t, ht, _, _, heq⟩ := hp z (by simpa using hz)
    exact List.mem_iff_getElem.mpr ⟨t, ht, heq⟩

end R0067
