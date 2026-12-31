import R0067.PlaneBase
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup

/-!
# Local incidence in a lattice subdivision

A unit edge is directed. An edge can have no interior points, so its two
endpoints may both be graph vertices. In this case uniqueness uses the
underlying simple graph. At a subdivision point it uses disjoint interiors
and the fact that a simple trace cannot run back over the same segment.
-/

namespace R0067.Plane

variable {V : Type*} {G : SimpleGraph V} {t : Paths G}
  {d e : G.Dart} {x y z : Pt}

private theorem split_at_unique {l r p q : List Pt}
    (hn : (l ++ x :: r).Nodup) (h : l ++ x :: r = p ++ x :: q) :
    l = p ∧ r = q := by
  have hm := (List.nodup_cons.mp (List.nodup_middle.mp hn)).1
  simp only [List.mem_append, not_or] at hm
  have hs := (List.append_cons_inj_of_notMem hm.1 hm.2).mp h
  exact ⟨hs.1, hs.2.2⟩

namespace Paths.Depart

theorem mem_left (h : t.Depart d x y) : x ∈ t.trace d := by
  obtain ⟨l, r, hl⟩ := h
  simp [hl]

theorem mem_right (h : t.Depart d x y) : y ∈ t.trace d := by
  obtain ⟨l, r, hl⟩ := h
  simp [hl]

theorem rev (h : t.Depart d x y) : t.Depart d.symm y x := by
  obtain ⟨l, r, hl⟩ := h
  exact ⟨r.reverse, l.reverse, by simp [t.reverse, hl]⟩

theorem step (h : t.Depart d x y) : UnitStep x y := by
  obtain ⟨l, r, hl⟩ := h
  have hc := t.chain d
  rw [hl] at hc
  exact (List.isChain_append_cons_cons.mp hc).2.1

theorem out (h : t.Depart d x y) (h' : t.Depart d x z) : y = z := by
  obtain ⟨l, r, hl⟩ := h
  obtain ⟨p, q, hp⟩ := h'
  have hn := t.nodup d
  rw [hl] at hn
  exact (List.cons.inj (split_at_unique hn (hl.symm.trans hp)).2).1

private theorem no_backtrack (h : t.Depart d x y) (h' : t.Depart d y x) : False := by
  obtain ⟨l, r, hl⟩ := h
  obtain ⟨p, q, hp⟩ := h'
  have hp' : t.trace d = (p ++ [y]) ++ x :: q := by simpa using hp
  have hn := t.nodup d
  rw [hl] at hn
  have he := (split_at_unique hn (hl.symm.trans hp')).1
  exact hn.disjoint (show y ∈ l by simp [he]) (by simp)

/-- The last point has no outgoing step in this orientation. -/
theorem ne_end (h : t.Depart d x y) : x ≠ t.pos d.snd := by
  obtain ⟨l, r, hl⟩ := h
  have hn := t.nodup d
  rw [hl] at hn
  have he := t.head d.symm
  rw [t.reverse, List.head?_reverse, hl, List.getLast?_append_cons,
    List.getLast?_cons_cons] at he
  intro hx
  exact (List.nodup_cons.mp hn.of_append_right).1 (hx.symm ▸ List.mem_of_getLast? he)

theorem source {v : V} (h : t.Depart d (t.pos v) y) : d.fst = v := by
  rcases t.avoid d v h.mem_left with hv | hv
  · exact hv.symm
  · exact (h.ne_end (congrArg t.pos hv)).elim

theorem inside (h : t.Depart d x y) (h' : t.Depart e x z)
    (hx : ∀ v, x ≠ t.pos v) : d = e ∨ d = e.symm :=
  t.disjoint d e x h.mem_left h'.mem_left hx

theorem inside_pair (h : t.Depart d x y) (hx : ∀ v, x ≠ t.pos v) :
    ∃ z, t.Depart d.symm x z := by
  obtain ⟨l, r, hl⟩ := h
  have hne : l ≠ [] := by
    intro he
    have hf := t.head d
    rw [hl, he] at hf
    exact hx d.fst (Option.some.inj hf)
  obtain ⟨z, p, hp⟩ := List.exists_cons_of_ne_nil (show l.reverse ≠ [] by simp [hne])
  refine ⟨z, (y :: r).reverse, p, ?_⟩
  rw [t.reverse, hl, List.reverse_append, List.reverse_cons, hp, List.append_assoc]
  rfl

theorem unique (h : t.Depart d x y) (h' : t.Depart e x y) : d = e := by
  have key (he : d = e ∨ d = e.symm) : d = e := by
    rcases he with he | he
    · exact he
    · subst d
      exact (h.no_backtrack h'.rev).elim
  by_cases hx : ∃ v, x = t.pos v
  · obtain ⟨v, rfl⟩ := hx
    by_cases hy : ∃ w, y = t.pos w
    · obtain ⟨w, rfl⟩ := hy
      exact SimpleGraph.Dart.ext d e
        (Prod.ext (h.source.trans h'.source.symm) (h.rev.source.trans h'.rev.source.symm))
    · exact key (t.disjoint d e y h.mem_right h'.mem_right (not_exists.mp hy))
  · exact key (h.inside h' (not_exists.mp hx))

theorem joint_interior (h : t.Depart d x y) (h' : t.Depart d y z) :
    ∀ v, y ≠ t.pos v := by
  rintro v rfl
  exact d.adj.ne (h'.source.trans h.rev.source.symm)

end Paths.Depart

namespace Paths

theorem exists_out (t : Paths G) (d : G.Dart) :
    ∃ y, t.Depart d (t.pos d.fst) y := by
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp (t.head d)
  cases l with
  | nil =>
    have he := t.head d.symm
    rw [t.reverse, hl] at he
    exact (d.adj.ne (t.injective (by simpa using he))).elim
  | cons y r => exact ⟨y, [], r, hl⟩

/-- Propagate a statement from the first unit edge through each interior
joint of the trace. The step is never asked to cross a graph vertex. -/
theorem linked (t : Paths G) (d : G.Dart) (P : Pt → Pt → Prop)
    (h₀ : ∀ y, t.Depart d (t.pos d.fst) y → P (t.pos d.fst) y)
    (hs : ∀ x y z, t.Depart d x y → t.Depart d y z → (∀ v, y ≠ t.pos v) → P x y → P y z) :
    ∀ x y, t.Depart d x y → P x y := by
  rintro x y ⟨l, r, hl⟩
  induction l using List.reverseRecOn generalizing x y r with
  | nil =>
    have hh := t.head d
    rw [hl] at hh
    have hx : x = t.pos d.fst := Option.some.inj hh
    subst x
    exact h₀ y ⟨[], r, hl⟩
  | append_singleton l z ih =>
    have h : t.trace d = l ++ z :: x :: y :: r := by simpa using hl
    have hp : t.Depart d z x := ⟨l, y :: r, h⟩
    have hq : t.Depart d x y := ⟨l ++ [z], r, hl⟩
    exact hs z x y hp hq (hp.joint_interior hq) (ih z x (y :: r) h)

theorem regular (t : Paths G) : Regular t where
  unique _ _ _ _ h h' := h.unique h'
  out _ _ _ _ h h' := h.out h'
  rev _ _ _ h := h.rev
  step _ _ _ h := h.step
  source _ _ _ h := h.source
  exists_out := t.exists_out
  inside _ _ _ _ _ hx h h' := h.inside h' hx
  inside_pair _ _ _ hx h := h.inside_pair hx
  linked := t.linked

end Paths
end R0067.Plane
