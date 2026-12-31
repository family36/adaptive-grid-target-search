import R0067.Partition
import R0067.SwitchWalk
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# R0067 §3, the compressed graph

The arguments are the coarse coordinates of each square and the chronological
list of directed grid edges crossing block boundaries. Each side between two
neighboring corners carries exactly its own crossings, sorted by the sum of
the two doubled midpoint coordinates. Along a fixed side this key increases
with the varying coordinate. Parallel arcs have the same adjacency relation.
-/

namespace R0067.Compressed

variable {n d : ℕ}

abbrev Edge (n : ℕ) := Cell n × Cell n
abbrev Crossing (es : List (Edge n)) := {e // e ∈ es}
abbrev V (d : ℕ) (es : List (Edge n)) := Cell (d + 1) ⊕ (Crossing es ⊕ Bool)

variable {es : List (Edge n)} {f : Cell n → Cell d}

def cross (d : ℕ) (e : Crossing es) : V d es := .inr (.inl e)

theorem card_V (d : ℕ) (hnd : es.Nodup) :
    Fintype.card (V d es) = (d + 1) ^ 2 + es.length + 2 := by
  have hcard : Fintype.card (Crossing es) = es.toFinset.card :=
    Fintype.card_of_subtype _ (fun _ => List.mem_toFinset)
  rw [Fintype.card_sum, Fintype.card_sum, hcard, List.toFinset_card_of_nodup hnd,
    Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, sq, add_assoc]

def trace (d : ℕ) (es : List (Edge n)) : List (V d es) :=
  .inr (.inr false) :: (es.attach.map (cross d) ++ [.inr (.inr true)])

def CornerOf (c : Cell d) (x : Cell (d + 1)) : Prop :=
  (x.1.val = c.1.val ∨ x.1.val = c.1.val + 1) ∧
  (x.2.val = c.2.val ∨ x.2.val = c.2.val + 1)

def Side (x y : Cell (d + 1)) : Prop :=
  (x.1.val + 1 = y.1.val ∧ x.2.val = y.2.val) ∨
  (x.1.val = y.1.val ∧ x.2.val + 1 = y.2.val)

def Along (f : Cell n → Cell d) (x y : Cell (d + 1)) (e : Edge n) : Prop :=
  CornerOf (f e.1) x ∧ CornerOf (f e.1) y ∧ CornerOf (f e.2) x ∧ CornerOf (f e.2) y

def key (e : Edge n) : ℕ := e.1.1.val + e.2.1.val + (e.1.2.val + e.2.2.val)

open Classical in
noncomputable def interior (f : Cell n → Cell d) (es : List (Edge n))
    (x y : Cell (d + 1)) : List (Crossing es) :=
  (es.attach.filter (fun e => decide (Along f x y e.val))).mergeSort
    (fun a b => decide (key a.val ≤ key b.val))

noncomputable def side (f : Cell n → Cell d) (es : List (Edge n))
    (x y : Cell (d + 1)) : List (V d es) :=
  .inl x :: ((interior f es x y).map (cross d) ++ [.inl y])

def Route (f : Cell n → Cell d) (es : List (Edge n)) (l : List (V d es)) : Prop :=
  l = trace d es ∨ ∃ x y, Side x y ∧ l = side f es x y

def graph (f : Cell n → Cell d) (es : List (Edge n)) : SimpleGraph (V d es) where
  Adj a b := a ≠ b ∧ ∃ l, Route f es l ∧ ([a,b] <:+: l ∨ [b,a] <:+: l)
  symm := ⟨fun _ _ h => by
    obtain ⟨hn, l, hr, he⟩ := h
    exact ⟨Ne.symm hn, l, hr, he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance instDecidableAdj (f : Cell n → Cell d) (es : List (Edge n)) :
    DecidableRel (graph f es).Adj := Classical.decRel _

theorem route_chain {l : List (V d es)} (hr : Route f es l) (hn : l.Nodup) :
    l.IsChain (graph f es).Adj := by
  refine (List.isChain_isInfix l).imp ?_
  intro a b h
  refine ⟨?_, l, hr, .inl h⟩
  simpa using hn.sublist h.sublist

private theorem crossing_nodup {l : List (Crossing es)} (hn : l.Nodup) (d : ℕ) :
    (l.map (cross d)).Nodup :=
  hn.map (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))

theorem trace_nodup (d : ℕ) (hnd : es.Nodup) : (trace d es).Nodup := by
  have h := crossing_nodup hnd.attach d
  rw [trace, List.nodup_cons, List.nodup_append_comm, List.singleton_append, List.nodup_cons]
  exact ⟨by simp [cross], by simp [cross], h⟩

theorem trace_chain (f : Cell n → Cell d) (hnd : es.Nodup) :
    (trace d es).IsChain (graph f es).Adj :=
  route_chain (.inl rfl) (trace_nodup _ hnd)

variable {x y : Cell (d + 1)}

theorem side_chain (f : Cell n → Cell d) (hnd : es.Nodup) (hxy : Side x y) :
    (side f es x y).IsChain (graph f es).Adj := by
  have hne : x ≠ y := by
    rintro rfl
    simp [Side] at hxy
  apply route_chain (.inr ⟨x, y, hxy, rfl⟩)
  rw [side, List.nodup_cons, List.nodup_append_comm, List.singleton_append, List.nodup_cons]
  refine ⟨by simp [cross, hne], by simp [cross], crossing_nodup ?_ d⟩
  exact (hnd.attach.filter _).mergeSort

theorem mem_side {z : V d es} :
    z ∈ side f es x y ↔
      z = .inl x ∨ z = .inl y ∨ ∃ e : Crossing es, Along f x y e.val ∧ z = cross d e := by
  simp only [side, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false,
    interior, List.mem_mergeSort, List.mem_filter, List.mem_attach, true_and, decide_eq_true_eq]
  rw [or_comm (b := z = .inl y)]
  simp only [eq_comm (a := cross d _)]

/-- Incidence on *any* block boundary, including unselected blocks. -/
def Incident (f : Cell n → Cell d) (c : Cell d) : V d es → Prop
  | .inl x => CornerOf c x
  | .inr (.inl e) => c = f e.val.1 ∨ c = f e.val.2
  | .inr (.inr _) => False

open Classical in
noncomputable def boundary (f : Cell n → Cell d) (es : List (Edge n))
    (u : Fin (d ^ 2)) : Finset (V d es) :=
  Finset.univ.filter (Incident f ((Partition.snake d).symm u))

@[simp] theorem mem_boundary {u : Fin (d ^ 2)} {z : V d es} :
    z ∈ boundary f es u ↔ Incident f ((Partition.snake d).symm u) z := by
  simp [boundary]

end R0067.Compressed
