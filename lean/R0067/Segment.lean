import R0067.Spec
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! Chronological edges of a list path, adapted from the online Snake proof. -/

namespace R0067.Segment

variable {n : ℕ} {u : Cell n}

/-- The directed moves, listed in chronological order from the initial head u. -/
def edges (u : Cell n) : List (Cell n) → List (Cell n × Cell n)
  | [] => []
  | v :: p => (u, v) :: edges v p

variable {p : List (Cell n)} {e : Cell n × Cell n}

theorem edges_adj (hc : (u :: p).IsChain Adj) (he : e ∈ edges u p) : Adj e.1 e.2 := by
  induction p generalizing u with
  | nil => simp [edges] at he
  | cons v p ih =>
    obtain ⟨huv, hc'⟩ := List.isChain_cons_cons.mp hc
    rw [edges] at he
    rcases List.mem_cons.mp he with rfl | he'
    · exact huv
    · exact ih hc' he'

theorem edges_snd (u : Cell n) (p : List (Cell n)) : (edges u p).map Prod.snd = p := by
  induction p generalizing u with
  | nil => rfl
  | cons v p ih => simp [edges, ih]

theorem edges_nodup (hd : (u :: p).Nodup) : (edges u p).Nodup := by
  have hn : ((edges u p).map Prod.snd).Nodup := by
    rw [edges_snd]
    exact (List.nodup_cons.mp hd).2
  exact hn.of_map Prod.snd

theorem edges_no_reverse (hd : (u :: p).Nodup) (he : e ∈ edges u p) :
    e.swap ∉ edges u p := by
  induction p generalizing u e with
  | nil => simp [edges] at he
  | cons v p ih =>
    obtain ⟨hu, hd'⟩ := List.nodup_cons.mp hd
    have hf : (v, u) ∉ edges u (v :: p) := by
      intro h
      have hm := List.mem_map_of_mem (f := Prod.snd) h
      rw [edges_snd] at hm
      exact hu hm
    rw [edges] at he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hf
    · intro he''
      rw [edges] at he''
      rcases List.mem_cons.mp he'' with h | h
      · have eq : e = (v, u) := by
          simpa using congrArg Prod.swap h
        subst e
        rw [edges] at hf
        exact hf (List.mem_cons_of_mem _ he')
      · exact ih hd' he' h

end R0067.Segment
