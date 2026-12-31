import R0067.Graph
import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# Connectivity and incidence of the compressed graph

Every crossing lies on the side shared by the two consecutive blocks.
Walks inside one boundary may use all its crossings, whether or not they
are selected entries. Neither path endpoint lies on a boundary.
-/

namespace R0067.Compressed

open Partition Classical

variable {n d : ℕ} {es : List (Edge n)} {f : Cell n → Cell d}
variable {x y : Cell (d+1)} {c a b : Cell d}

theorem shared_side (hab : Adj a b) :
    ∃ x y, Side x y ∧ CornerOf a x ∧ CornerOf a y ∧ CornerOf b x ∧ CornerOf b y := by
  simp only [Adj, Nat.dist] at hab
  have hor : (a.1.val + 1 = b.1.val ∧ a.2.val = b.2.val) ∨
      (b.1.val + 1 = a.1.val ∧ b.2.val = a.2.val) ∨
      (a.1.val = b.1.val ∧ a.2.val + 1 = b.2.val) ∨
      (a.1.val = b.1.val ∧ b.2.val + 1 = a.2.val) := by omega
  rcases hor with h | h | h | h
  · refine ⟨(a.1.succ, a.2.castSucc), (a.1.succ, a.2.succ), ?_⟩
    simp [Side, CornerOf, h.1, h.2]
  · refine ⟨(b.1.succ, b.2.castSucc), (b.1.succ, b.2.succ), ?_⟩
    simp [Side, CornerOf, h.1, h.2]
  · refine ⟨(a.1.castSucc, a.2.succ), (a.1.succ, a.2.succ), ?_⟩
    simp [Side, CornerOf, h.1, h.2]
  · refine ⟨(b.1.castSucc, b.2.succ), (b.1.succ, b.2.succ), ?_⟩
    simp [Side, CornerOf, h.1, h.2]

theorem only_two (hxy : Side x y) (hab : Adj a b)
    (hax : CornerOf a x) (hay : CornerOf a y)
    (hbx : CornerOf b x) (hby : CornerOf b y)
    (hcx : CornerOf c x) (hcy : CornerOf c y) : c = a ∨ c = b := by
  have hne : a ≠ b := by rintro rfl; simp [Adj] at hab
  simp only [Ne, CornerOf, Side, Prod.ext_iff, Fin.ext_iff] at hax hay hbx hby hcx hcy hxy hne ⊢
  omega

theorem side_incident (ha : ∀ e ∈ es, Adj (f e.1) (f e.2))
    (hxy : Side x y) (hx : CornerOf c x) (hy : CornerOf c y)
    (z : V d es) (hz : z ∈ side f es x y) : Incident f c z := by
  rcases mem_side.mp hz with rfl | rfl | ⟨e, ⟨hax,hay,hbx,hby⟩, rfl⟩
  · exact hx
  · exact hy
  · exact only_two hxy (ha _ e.property) hax hay hbx hby hx hy

theorem touch (f : Cell n → Cell d) (es : List (Edge n)) (u v : Fin (d^2))
    (he : u.val + 1 = v.val) :
    ∃ z ∈ boundary f es u, z ∈ boundary f es v := by
  obtain ⟨x, _, _, hx, _, hy, _⟩ := shared_side (consecutive_adj he)
  exact ⟨.inl x, mem_boundary.mpr hx, mem_boundary.mpr hy⟩

/-- Each touching block has a distinct pair of offsets from this corner. -/
theorem corner_degree (f : Cell n → Cell d) (es : List (Edge n)) [DecidableEq (V d es)]
    (x : Cell (d+1)) :
    (Finset.univ.filter fun u => Sum.inl x ∈ boundary f es u).card ≤ 4 := by
  let code : Fin (d^2) → Bool × Bool := fun u =>
    (decide (x.1.val = ((snake d).symm u).1.val), decide (x.2.val = ((snake d).symm u).2.val))
  have ht : (Finset.univ : Finset (Bool × Bool)).card = 4 := by simp
  rw [← ht]
  apply Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_univ _)
  intro u hu v hv heq
  have hcu : CornerOf ((snake d).symm u) x := mem_boundary.mp (Finset.mem_filter.mp hu).2
  have hcv : CornerOf ((snake d).symm v) x := mem_boundary.mp (Finset.mem_filter.mp hv).2
  apply (snake d).symm.injective
  simp only [code, Prod.mk.injEq, decide_eq_decide] at heq
  simp only [CornerOf, Prod.ext_iff, Fin.ext_iff] at hcu hcv ⊢
  omega

theorem crossing_degree (f : Cell n → Cell d) [DecidableEq (V d es)] (e : Crossing es) :
    (Finset.univ.filter fun u => cross d e ∈ boundary f es u).card ≤ 2 := by
  let S : Finset (Fin (d^2)) := {snake d (f e.val.1), snake d (f e.val.2)}
  refine (Finset.card_le_card (t := S) ?_).trans Finset.card_le_two
  intro u hu
  have hc := mem_boundary.mp (Finset.mem_filter.mp hu).2
  change (snake d).symm u = f e.val.1 ∨ (snake d).symm u = f e.val.2 at hc
  simpa [S, Equiv.symm_apply_eq] using hc

theorem degree (f : Cell n → Cell d) [DecidableEq (V d es)] (z : V d es) :
    (Finset.univ.filter fun u => z ∈ boundary f es u).card ≤ 4 := by
  rcases z with x | (e | q)
  · exact corner_degree _ _ _
  · exact (crossing_degree f e).trans (by decide)
  · simp [Incident]

/-- Supported walks are closed under reversal and concatenation. -/
def Within (f : Cell n → Cell d) (es : List (Edge n)) (c : Cell d)
    (z w : V d es) : Prop :=
  ∃ p : (graph f es).Walk z w, ∀ t ∈ p.support, Incident f c t

variable {z w t : V d es}

theorem Within.symm (h : Within f es c z w) : Within f es c w z := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun t ht => hp t (by simpa using ht)⟩

theorem Within.trans (h : Within f es c z w) (g : Within f es c w t) :
    Within f es c z t := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  refine ⟨p.append q, fun v hv => ?_⟩
  exact ((SimpleGraph.Walk.mem_support_append_iff _ _).mp hv).elim (hp v) (hq v)

theorem side_within (hnd : es.Nodup) (ha : ∀ e ∈ es, Adj (f e.1) (f e.2))
    (hxy : Side x y) (hx : CornerOf c x) (hy : CornerOf c y)
    (hz : z ∈ side f es x y) (hw : w ∈ side f es x y) :
    Within f es c z w := by
  obtain ⟨p, hp⟩ := walk_of_isChain (side_chain f hnd hxy) z w hz hw
  exact ⟨p, fun t ht => side_incident ha hxy hx hy t (hp t ht)⟩

theorem end_within (hnd : es.Nodup) (ha : ∀ e ∈ es, Adj (f e.1) (f e.2))
    (hxy : Side x y) (hx : CornerOf c x) (hy : CornerOf c y) :
    Within f es c (.inl x) (.inl y) :=
  side_within hnd ha hxy hx hy (mem_side.mpr (.inl rfl)) (mem_side.mpr (.inr (.inl rfl)))


def base (c : Cell d) : Cell (d+1) := (c.1.castSucc, c.2.castSucc)

/-- Within each block, join any corner to its lower-index corner. -/
theorem corner_within (hnd : es.Nodup) (ha : ∀ e ∈ es, Adj (f e.1) (f e.2))
    (hx : CornerOf c x) : Within f es c (.inl (base c)) (.inl x) := by
  let u : Cell (d+1) := (c.1.succ, c.2.castSucc)
  let v : Cell (d+1) := (c.1.castSucc, c.2.succ)
  let w : Cell (d+1) := (c.1.succ, c.2.succ)
  have h₀ : CornerOf c (base c) := by simp [base, CornerOf]
  have hu : CornerOf c u := by simp [u, CornerOf]
  have hv : CornerOf c v := by simp [v, CornerOf]
  have hw : CornerOf c w := by simp [w, CornerOf]
  have h : x = base c ∨ x = u ∨ x = v ∨ x = w := by
    simp only [base, u, v, w, Prod.ext_iff, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    unfold CornerOf at hx
    omega
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨.nil, fun z hz => (SimpleGraph.Walk.mem_support_nil_iff.mp hz).symm ▸
      (show Incident f c (Sum.inl (base c) : V d es) from h₀)⟩
  · exact end_within hnd ha (by simp [Side, base, u]) h₀ hu
  · exact end_within hnd ha (by simp [Side, base, v]) h₀ hv
  · exact (end_within hnd ha (by simp [Side, base, u]) h₀ hu).trans
      (end_within hnd ha (by simp [Side, u, w]) hu hw)

theorem from_base (hnd : es.Nodup) (ha : ∀ e ∈ es, Adj (f e.1) (f e.2))
    (hz : Incident f c z) : Within f es c (.inl (base c)) z := by
  rcases z with x | (e | q)
  · exact corner_within hnd ha hz
  · obtain ⟨x,y,hxy,hax,hay,hbx,hby⟩ := shared_side (ha _ e.property)
    have hx : CornerOf c x := by
      rcases (show c = f e.val.1 ∨ c = f e.val.2 from hz) with rfl | rfl <;> assumption
    have hy : CornerOf c y := by
      rcases (show c = f e.val.1 ∨ c = f e.val.2 from hz) with rfl | rfl <;> assumption
    apply (corner_within hnd ha hx).trans
    exact side_within hnd ha hxy hx hy (mem_side.mpr (.inl rfl))
      (mem_side.mpr (.inr (.inr ⟨e, ⟨hax, hay, hbx, hby⟩, rfl⟩)))
  · exact False.elim hz

theorem boundary_connected (hnd : es.Nodup) (ha : ∀ e ∈ es, Adj (f e.1) (f e.2))
    (u : Fin (d^2)) (z w : V d es) (hz : z ∈ boundary f es u) (hw : w ∈ boundary f es u) :
    ∃ p : (graph f es).Walk z w, ∀ t ∈ p.support, t ∈ boundary f es u := by
  obtain ⟨p,hp⟩ := (from_base hnd ha (mem_boundary.mp hz)).symm.trans
    (from_base hnd ha (mem_boundary.mp hw))
  exact ⟨p, fun t ht => mem_boundary.mpr (hp t ht)⟩

theorem side_reachable (f : Cell n → Cell d) (hnd : es.Nodup) (hxy : Side x y) :
    (graph f es).Reachable (.inl x) (.inl y) := by
  obtain ⟨p, _⟩ := walk_of_isChain (side_chain f hnd hxy) (.inl x) (.inl y)
    (mem_side.mpr (.inl rfl)) (mem_side.mpr (.inr (.inl rfl)))
  exact ⟨p⟩

/-- The alternating row order on the corners visits them all by adjacent steps. -/
theorem corners_reachable (f : Cell n → Cell d) (hnd : es.Nodup) (x : Cell (d+1)) :
    (graph f es).Reachable (.inl ((snake (d+1)).symm 0)) (.inl x) := by
  have hall : ∀ i : Fin ((d+1)^2), (graph f es).Reachable (.inl ((snake (d+1)).symm 0))
      (.inl ((snake (d+1)).symm i)) := by
    intro i
    induction i using Fin.induction with
    | zero => exact .rfl
    | succ j ih =>
      have ha : Adj ((snake (d+1)).symm j.castSucc) ((snake (d+1)).symm j.succ) :=
        consecutive_adj rfl
      have h : Side ((snake (d+1)).symm j.castSucc) ((snake (d+1)).symm j.succ) ∨
          Side ((snake (d+1)).symm j.succ) ((snake (d+1)).symm j.castSucc) := by
        simp only [Side, Adj, Nat.dist] at ha ⊢
        omega
      exact ih.trans (h.elim (side_reachable f hnd) (fun h => (side_reachable f hnd h).symm))
  simpa only [Equiv.symm_apply_apply] using hall (snake (d+1) x)

theorem connected (he : es ≠ []) (hnd : es.Nodup)
    (ha : ∀ e ∈ es, Adj (f e.1) (f e.2)) : (graph f es).Connected := by
  let o : V d es := .inl ((snake (d+1)).symm 0)
  have hx : ∀ e : Crossing es, (graph f es).Reachable o (cross d e) := by
    intro e
    obtain ⟨p,_⟩ := from_base hnd ha
      (show Incident f (f e.val.1) (cross d e) from .inl rfl)
    exact (corners_reachable f hnd (base (f e.val.1))).trans ⟨p⟩
  refine (graph f es).connected_iff_exists_forall_reachable.mpr ⟨o, ?_⟩
  rintro (x | (e | q))
  · exact corners_reachable f hnd x
  · exact hx e
  · obtain ⟨e, hem⟩ := List.exists_mem_of_ne_nil es he
    let a : Crossing es := ⟨e, hem⟩
    have hm : cross d a ∈ trace d es := by
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map_of_mem (f := cross d) (List.mem_attach _ a)))
    have hq : Sum.inr (Sum.inr q) ∈ trace d es := by cases q <;> simp [trace]
    obtain ⟨p,_⟩ := walk_of_isChain (trace_chain f hnd) _ _ hm hq
    exact (hx a).trans ⟨p⟩

theorem nonempty_dart (f : Cell n → Cell d) (hnd : es.Nodup) :
    Nonempty (graph f es).Dart := by
  have h : 0 + 1 < (trace d es).length := by simp [trace]
  exact ⟨⟨((trace d es)[0], (trace d es)[1]), (trace_chain f hnd).getElem 0 h⟩⟩

#print axioms connected
#print axioms nonempty_dart
#print axioms boundary_connected
#print axioms degree

end R0067.Compressed
