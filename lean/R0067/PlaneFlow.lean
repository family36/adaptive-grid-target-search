import R0067.PlaneLattice
import R0067.PlaneDarts

/-!
Extend a mod-two edge set to its lattice subdivision, zero elsewhere.
At a compressed vertex the new sum is the original incidence sum. Inside
an arc there are precisely two occupied slots carrying the same label.
-/

namespace R0067.Plane.Paths

open Finset

noncomputable section

variable {V : Type*} {G : SimpleGraph V} (t : Paths G)

def uses (d : G.Dart) (p : Pt) (i : Dir) : Prop :=
  ∃ q, t.Depart d p q ∧ angle p q = i

def busy (p : Pt) (i : Dir) : Prop := ∃ d, t.uses d p i

theorem uses_step {d : G.Dart} {p q : Pt} (u : UnitStep p q) :
    t.uses d p (angle p q) ↔ t.Depart d p q := by
  constructor
  · rintro ⟨r, hr, he⟩
    rw [← angle_unique hr.step u he]
    exact hr
  · exact fun h => ⟨q, h, rfl⟩

def firstDir (d : G.Dart) : Dir :=
  angle (t.pos d.fst) (t.exists_out d).choose

theorem firstDir_spec {d : G.Dart} {q : Pt} (h : t.Depart d (t.pos d.fst) q) :
    t.firstDir d = angle (t.pos d.fst) q :=
  congrArg (angle (t.pos d.fst)) ((t.exists_out d).choose_spec.out h)

theorem firstDir_uses (d : G.Dart) : t.uses d (t.pos d.fst) (t.firstDir d) :=
  ⟨_, (t.exists_out d).choose_spec, rfl⟩

theorem uses_unique {d e : G.Dart} {p : Pt} {i : Dir}
    (h : t.uses d p i) (h' : t.uses e p i) : d = e := by
  obtain ⟨q, hq, rfl⟩ := h
  exact hq.unique ((t.uses_step hq.step).mp h')

theorem firstDir_inj (d e : G.Dart) (h : d.fst = e.fst) (h' : t.firstDir d = t.firstDir e) :
    d = e := by
  apply t.uses_unique (t.firstDir_uses d)
  rw [h, h']
  exact t.firstDir_uses e

theorem busy_vertex (v : V) : t.busy (t.pos v) = occupied t.firstDir v := by
  funext i
  apply propext
  constructor
  · rintro ⟨d, q, h, rfl⟩
    obtain rfl := h.source
    exact ⟨d, rfl, t.firstDir_spec h⟩
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨d, t.firstDir_uses d⟩

theorem turn_inside {d : G.Dart} {x y z : Pt}
    (a : t.Depart d x y) (b : t.Depart d y z) (hy : ∀ v, y ≠ t.pos v) :
    turn (t.busy y) (angle y x) = angle y z := by
  refine turn_pair (S := t.busy y) ⟨d.symm, x, a.rev, rfl⟩ ⟨d, z, b, rfl⟩ ?_ ?_
  · intro he
    exact d.symm_ne (t.uses_unique (p := y) (i := angle y z)
      ⟨x, a.rev, he⟩ ⟨z, b, rfl⟩)
  · rintro _ ⟨e, q, hq, rfl⟩
    rcases hq.inside b hy with rfl | rfl
    · exact .inr (congrArg (angle y) (hq.out b))
    · exact .inl (congrArg (angle y) (hq.out a.rev))

variable [Fintype V] [DecidableRel G.Adj]

open Classical in
def liftFlow (c : G.Dart → ZMod 2) : Flow :=
  fun p i => ∑ d with t.uses d p i, c d

theorem liftFlow_zero (c : G.Dart → ZMod 2) {p : Pt} {i : Dir} (h : ¬ t.busy p i) :
    t.liftFlow c p i = 0 := by
  classical
  unfold liftFlow
  exact sum_eq_zero fun d hd => (h ⟨d, (mem_filter.mp hd).2⟩).elim

theorem liftFlow_eq (c : G.Dart → ZMod 2) {p : Pt} {i : Dir} {d : G.Dart}
    (h : t.uses d p i) : t.liftFlow c p i = c d := by
  classical
  have he : univ.filter (fun e => t.uses e p i) = {d} := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun he => t.uses_unique he h, fun he => he.symm ▸ h⟩
  unfold liftFlow
  rw [he, sum_singleton]

theorem liftFlow_symm (c : G.Dart → ZMod 2) (hc : ∀ d, c d.symm = c d)
    {p q : Pt} (u : UnitStep p q) :
    t.liftFlow c p (angle p q) = t.liftFlow c q (angle q p) := by
  classical
  have u' : UnitStep q p := by simpa [UnitStep, Nat.dist_comm q.1, Nat.dist_comm q.2] using u
  unfold liftFlow
  apply sum_equiv (Kasteleyn.dartRev G)
  · intro d
    simp only [mem_filter, mem_univ, true_and, Kasteleyn.dartRev_apply,
      t.uses_step u, t.uses_step u']
    exact ⟨fun h => h.rev, fun h => by simpa using h.rev⟩
  · exact fun d _ => (hc d).symm

open Classical in
theorem sum_liftFlow (c : G.Dart → ZMod 2) (p : Pt) :
    ∑ i, t.liftFlow c p i = ∑ d with ∃ q, t.Depart d p q, c d := by
  unfold liftFlow
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases hd : ∃ q, t.Depart d p q
  · rw [ite_eq_left hd]
    obtain ⟨q, hq⟩ := hd
    have hu : ∀ i, t.uses d p i ↔ angle p q = i := by
      intro i
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact congrArg _ (hq.out hr)
      · exact fun h => ⟨q, hq, h⟩
    simp [hu]
  · have hu : ∀ i, ¬ t.uses d p i := by
      rintro _ ⟨r, hr, _⟩
      exact hd ⟨r, hr⟩
    simp [hd, hu]

variable [DecidableEq V]

theorem liftFlow_closed (c : G.Dart → ZMod 2)
    (hc : ∀ d, c d.symm = c d) (hv : ∀ v, ∑ d with d.fst = v, c d = 0) :
    Closed (t.liftFlow c) := by
  classical
  constructor
  · intro y
    apply t.liftFlow_zero
    rintro ⟨d, q, _, h⟩
    exact west_empty h
  · intro x y
    have u : UnitStep (x+1,y) (x,y) := by simp [UnitStep, Nat.dist]
    simpa [angle] using t.liftFlow_symm c hc u
  · intro x y
    have u : UnitStep (x,y+1) (x,y) := by simp [UnitStep, Nat.dist]
    simpa [angle] using t.liftFlow_symm c hc u
  · intro p
    rw [t.sum_liftFlow]
    by_cases hp : ∃ v, p = t.pos v
    · obtain ⟨v, rfl⟩ := hp
      have he (d : G.Dart) : (∃ q, t.Depart d (t.pos v) q) ↔ d.fst = v := by
        constructor
        · rintro ⟨q, hq⟩
          exact hq.source
        · rintro rfl
          exact t.exists_out d
      simpa only [he] using hv v
    · have hne := not_exists.mp hp
      by_cases hd : ∃ d q, t.Depart d p q
      · obtain ⟨d, q, hq⟩ := hd
        have he : univ.filter (fun e => ∃ r, t.Depart e p r) = {d, d.symm} := by
          ext e
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨r, hr⟩
            exact hr.inside hq hne
          · rintro (rfl | rfl)
            · exact ⟨q,hq⟩
            · exact hq.inside_pair hne
        rw [he, sum_pair d.symm_ne.symm, hc, Kasteleyn.ZMod.two_add_self]
      · exact sum_eq_zero fun d hd' => (hd ⟨d, (mem_filter.mp hd').2⟩).elim

end
end R0067.Plane.Paths

#print axioms R0067.Plane.Paths.liftFlow_closed
