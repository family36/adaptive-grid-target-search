import R0067.Segment
import R0067.Partition

/-!
# Boundary crossings on a simple grid path

Keep the directed edges in chronological order. In particular, crossing the
same side of a block several times contributes several different entries.
Twice the midpoint gives integral coordinates for each intersection.
-/

namespace R0067

variable {n R : ℕ} {b : Cell n → Fin R} {u : Cell n} {p : List (Cell n)}
  {e f : Cell n × Cell n}

def crossings (b : Cell n → Fin R) (u : Cell n) (p : List (Cell n)) :
    List (Cell n × Cell n) :=
  (Segment.edges u p).filter fun e => decide (b e.1 ≠ b e.2)

@[simp] theorem mem_crossings :
    e ∈ crossings b u p ↔ e ∈ Segment.edges u p ∧ b e.1 ≠ b e.2 := by
  simp [crossings]

theorem crossings_nodup (hd : (u :: p).Nodup) : (crossings b u p).Nodup :=
  (Segment.edges_nodup hd).filter _

def twiceMidpoint (e : Cell n × Cell n) : ℕ × ℕ :=
  (e.1.1.val + e.2.1.val, e.1.2.val + e.2.2.val)

theorem edge_eq_or_swap_of_midpoint (he : Adj e.1 e.2) (hf : Adj f.1 f.2)
    (h : twiceMidpoint e = twiceMidpoint f) : e = f ∨ e.swap = f := by
  rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases f with ⟨⟨i, j⟩, ⟨k, l⟩⟩
  simp only [Adj, Nat.dist] at he hf
  simp only [twiceMidpoint, Prod.swap_prod_mk, Prod.mk.injEq] at h ⊢
  omega

theorem crossing_midpoints_nodup (hc : (u :: p).IsChain Adj) (hd : (u :: p).Nodup) :
    ((crossings b u p).map twiceMidpoint).Nodup := by
  apply (crossings_nodup hd).map_on
  intro e he f hf heq
  have he' := (mem_crossings.mp he).1
  have hf' := (mem_crossings.mp hf).1
  rcases edge_eq_or_swap_of_midpoint (Segment.edges_adj hc he') (Segment.edges_adj hc hf')
      heq with h | h
  · exact h
  · exact (Segment.edges_no_reverse hd he' (h.symm ▸ hf')).elim

end R0067
