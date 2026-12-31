import CutWords
import R0067.GraphWalk
import R0067.Crossings

/-!
# Time-ordered colours on a compressed path

Read the trace up to its last crossing and carry a colour at each entrance.
At a separator vertex carry the previous colour. This counts at most one
change per separator vertex even before taking the sublist of targets.
-/

open R0067 R0067.Compressed R0067.Partition

namespace Cutoff

private def fits (o : Option (Fin 128)) (i : Fin 128) : Prop :=
  ∀ j, o = some j → i = j

/-- Skipping an unselected time cannot cost more than keeping it. -/
private theorem skip_time (i j : Fin 128) (ts : List (Fin 128)) :
    switches (i :: ts) ≤ (if i = j then 0 else 1) + switches (j :: ts) := by
  by_cases h : i = j
  · simp [h]
  rw [ite_eq_right h]
  cases ts with
  | nil => simp [switches]
  | cons a ts =>
    rw [switches, switches]
    split <;> omega

section
variable {A : Type} [DecidableEq A] {Z : Finset A} {c : A → Fin 128}

private def hits (Z : Finset A) (vs : List A) : ℕ :=
  (vs.filter fun v => decide (v ∈ Z)).length

private theorem hits_cons (v : A) (vs : List A) :
    hits Z (v :: vs) = (if v ∈ Z then 1 else 0) + hits Z vs := by
  by_cases h : v ∈ Z <;> simp [hits, h, Nat.add_comm]

private theorem hits_bound {vs : List A} (hd : vs.Nodup) : hits Z vs ≤ Z.card := by
  unfold hits
  rw [← List.toFinset_card_of_nodup (hd.filter _)]
  apply Finset.card_le_card
  intro v hv
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2

/-- Keep the old colour upon entering a deleted vertex. Every change then
    leaves a deleted vertex, so that each such vertex is charged at most once. -/
private theorem entry_colour {v y : A} {i : Fin 128} {o : Option (Fin 128)}
    (hv : v ∉ Z → c v = i) (hxy : v ∉ Z → y ∉ Z → c v = c y)
    (hb : ∀ j, o = some j → y ∉ Z ∧ c y = j) :
    ∃ j, fits o j ∧ (y ∉ Z → c y = j) ∧
      (if i = j then 0 else 1) ≤ (if v ∈ Z then 1 else 0) := by
  by_cases hy : y ∈ Z
  · exact ⟨i, fun j hj => ((hb j hj).1 hy).elim, fun h => (h hy).elim, by simp⟩
  refine ⟨c y, fun j hj => (hb j hj).2, fun _ => rfl, ?_⟩
  by_cases hx : v ∈ Z
  · rw [ite_eq_left hx]
    split <;> decide
  · simp [hx, (hv hx).symm.trans (hxy hx hy)]

/-- The head v records the entrance to the current stay (or the start).
    The suffix vs is in one-to-one order with the remaining crossings.
    No change of vertex or colour occurs while moving inside a block. -/
private theorem paint {N R : ℕ} {G : SimpleGraph A}
    (f : Cell N → Fin R) (w : Fin R → Option (Fin 128))
    (hc : ∀ x y, x ∉ Z → y ∉ Z → G.Adj x y → c x = c y)
    {u : Cell N} {p xs : List (Cell N)} {v : A} {vs : List A} {i : Fin 128}
    (hu : fits (w (f u)) i) (hv : v ∉ Z → c v = i)
    (ht : (v :: vs).IsChain G.Adj)
    (hb : List.Forall₂ (fun e y => ∀ j, w (f e.2) = some j → y ∉ Z ∧ c y = j)
      (crossings f u p) vs)
    (hsub : xs.Sublist p) :
    ∃ ts, List.Forall₂ (fun x j => fits (w (f x)) j) xs ts ∧
      switches (i :: ts) ≤ hits Z (v :: vs) := by
  induction p generalizing u xs v vs i with
  | nil =>
    have hnil := List.sublist_nil.mp hsub
    subst xs
    exact ⟨[], .nil, by simp [switches]⟩
  | cons x p ih =>
    have step : ∃ (y : A) (ys : List A) (j : Fin 128),
        fits (w (f x)) j ∧ (y ∉ Z → c y = j) ∧ (y :: ys).IsChain G.Adj ∧
        List.Forall₂ (fun e z => ∀ k, w (f e.2) = some k → z ∉ Z ∧ c z = k)
          (crossings f x p) ys ∧
        (if i = j then 0 else 1) + hits Z (y :: ys) ≤ hits Z (v :: vs) := by
      by_cases he : f u = f x
      · have hcr : crossings f u (x :: p) = crossings f x p := by
          simp [crossings, Segment.edges, he]
        rw [hcr] at hb
        rw [he] at hu
        exact ⟨v, vs, i, hu, hv, ht, hb, by simp⟩
      · have hcr : crossings f u (x :: p) = (u, x) :: crossings f x p := by
          simp [crossings, Segment.edges, he]
        rw [hcr] at hb
        obtain ⟨y, ys, hxy, hb', rfl⟩ := List.forall₂_cons_left_iff.mp hb
        obtain ⟨ha, ht'⟩ := List.isChain_cons_cons.mp ht
        obtain ⟨j, hj, hy, hcost⟩ :=
          entry_colour hv (fun hv' hy' => hc v y hv' hy' ha) hxy
        refine ⟨y, ys, j, hj, hy, ht', hb', ?_⟩
        rw [hits_cons v]
        exact Nat.add_le_add hcost le_rfl
    obtain ⟨y, ys, j, hj, hy, ht', hb', hcost⟩ := step
    rcases List.sublist_cons_iff.mp hsub with h | ⟨xs', rfl, h⟩
    · obtain ⟨ts, hts, hs⟩ := ih hj hy ht' hb' h
      exact ⟨ts, hts, (skip_time i j ts).trans ((Nat.add_le_add le_rfl hs).trans hcost)⟩
    · obtain ⟨ts, hts, hs⟩ := ih hj hy ht' hb' h
      refine ⟨j :: ts, .cons hj hts, ?_⟩
      rw [switches]
      exact (Nat.add_le_add le_rfl hs).trans hcost

end

/-- A target in a regular block takes the colour of the entrance to its
    stay. Exceptional blocks accept every colour. -/
theorem temporal {N d K : ℕ} (g : Cell N → Cell d) (u : Cell N) (p : List (Cell N))
    (xs : Fin K → Cell N) (w : Fin (d^2) → Option (Fin 128))
    {es : List (Edge N)} (hes : es = crossings (fun x => snake d (g x)) u p)
    (Z : Finset (V d es)) (c : V d es → Fin 128)
    (hd : (u::p).Nodup) (hsub : (List.ofFn xs).Sublist p)
    (hz : 2^15 * Z.card < K) (hw : w (snake d (g u)) = none)
    (hc : ∀ x y, x ∉ Z → y ∉ Z → (graph g es).Adj x y → c x = c y)
    (hb : ∀ i v, v ∈ boundary g es i → ∀ j, w i = some j → v ∉ Z ∧ c v = j) :
    ∃ t : Fin K → Fin 128, 1024 * switches (List.ofFn t) ≤ K ∧
      ∀ j, w (snake d (g (xs j))) = none ∨ w (snake d (g (xs j))) = some (t j) := by
  let f := fun x => snake d (g x)
  let v : V d es := .inr (.inr false)
  let vs := es.attach.map (cross d)
  have hnd : es.Nodup := hes.symm ▸ crossings_nodup hd
  have hpre : v :: vs <+: trace d es := ⟨[.inr (.inr true)], rfl⟩
  have hchain := (trace_chain g hnd).prefix hpre
  have hstart : fits (w (f u)) (c v) := by
    simp [fits, f, hw]
  have hentry : List.Forall₂ (fun e y => ∀ j, w (f e.2) = some j → y ∉ Z ∧ c y = j)
      (crossings f u p) vs := by
    rw [show crossings f u p = es from hes.symm]
    refine List.forall₂_iff_get.mpr ⟨by simp [vs], ?_⟩
    intro i hi hi'
    apply hb
    rw [mem_boundary]
    simp [f, vs, cross, Incident]
  obtain ⟨ts, hts, hcost⟩ :=
    paint f w hc hstart (fun _ => rfl) hchain hentry hsub
  have hbound : switches ts ≤ Z.card := by
    have htail : switches ts ≤ switches (c v :: ts) := by
      cases ts with
      | nil => simp [switches]
      | cons _ _ =>
        conv_rhs => rw [switches]
        exact Nat.le_add_left _ _
    exact htail.trans (hcost.trans (hits_bound ((trace_nodup d hnd).sublist hpre.sublist)))
  have hlen : ts.length = K := by simpa using hts.length_eq.symm
  let t : Fin K → Fin 128 := fun j => ts[j.val]'(by rw [hlen]; exact j.isLt)
  have ht : List.ofFn t = ts := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hj'
      simp [t]
  refine ⟨t, by rw [ht]; omega, ?_⟩
  intro j
  have hj : fits (w (f (xs j))) (t j) := by
    have h := hts.get (i := j.val) (by simp) (by rw [hlen]; exact j.isLt)
    simpa [t] using h
  change w (f (xs j)) = none ∨ w (f (xs j)) = some (t j)
  cases heq : w (f (xs j)) with
  | none => exact .inl rfl
  | some k => exact .inr (congrArg some (hj k heq).symm)

#print axioms temporal

end Cutoff
