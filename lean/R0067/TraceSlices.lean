import Mathlib.Data.List.Nodup

/-!
# Consecutive marks on a simple list

A point in the interior of a run between adjacent marks determines the
ordered pair of marks uniquely. The indices used below are local to the
list, independent of a drawing of the path.
-/

namespace R0067.Compressed

variable {α : Type*} {xs t t' : List α} {a b a' b' z : α} {f : α → Bool}

theorem trace_slice_exists (h : [a,b] <:+: xs.filter f) :
    ∃ t : List α, (a :: (t ++ [b])) <:+: xs ∧ ∀ z ∈ t, ¬ f z := by
  obtain ⟨l, r, he⟩ := h
  rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at he
  obtain ⟨s, q, rfl, _, hq⟩ := List.append_eq_filter_iff.mp he
  obtain ⟨s', q', rfl, _, _, hq'⟩ := List.filter_eq_cons_iff.mp hq
  obtain ⟨t, r', rfl, ht, _, _⟩ := List.filter_eq_cons_iff.mp hq'
  exact ⟨t, ⟨s ++ s', r', by simp⟩, ht⟩

private theorem marked_decomp (h : (a :: (t ++ [b])) <:+: xs)
    (ha : f a) (hb : f b) (ht : ∀ z ∈ t, ¬ f z) (hz : z ∈ t) :
    ∃ l r, xs = l ++ z :: r ∧ (l.filter f).getLast? = some a ∧ (r.filter f).head? = some b := by
  obtain ⟨l, r, rfl⟩ := h
  obtain ⟨s, q, rfl⟩ := List.append_of_mem hz
  have hs : s.filter f = [] := List.filter_eq_nil_iff.mpr
    fun x hx => ht x (List.mem_append_left _ hx)
  have hq : q.filter f = [] := List.filter_eq_nil_iff.mpr
    fun x hx => ht x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  exact ⟨l ++ a :: s, q ++ b :: r, by simp, by simp [ha, hs],
    by simp [hb, hq]⟩

private theorem marker_index [DecidableEq α] {l r : List α}
    (hd : xs.Nodup) (h : xs = l ++ z :: r) : xs.idxOf z = l.length := by
  subst xs
  have hz : z ∉ l := fun hm => (List.nodup_append.mp hd).2.2 z hm z List.mem_cons_self rfl
  simp [List.idxOf_append_of_notMem hz]

theorem trace_slice_unique (hd : xs.Nodup)
    (h : (a :: (t ++ [b])) <:+: xs) (ha : f a) (hb : f b)
    (ht : ∀ z ∈ t, ¬ f z) (hz : z ∈ t)
    (h' : (a' :: (t' ++ [b'])) <:+: xs) (ha' : f a') (hb' : f b')
    (ht' : ∀ z ∈ t', ¬ f z) (hz' : z ∈ t') : a = a' ∧ b = b' := by
  classical
  obtain ⟨l, r, he, hl, hr⟩ := marked_decomp h ha hb ht hz
  obtain ⟨l', r', he', hl', hr'⟩ := marked_decomp h' ha' hb' ht' hz'
  obtain ⟨rfl, eq⟩ := List.append_inj (he.symm.trans he')
    ((marker_index hd he).symm.trans (marker_index hd he'))
  obtain rfl := (List.cons.inj eq).2
  exact ⟨Option.some.inj (hl.symm.trans hl'), Option.some.inj (hr.symm.trans hr')⟩

end R0067.Compressed
