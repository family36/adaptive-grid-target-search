import R0067.PlaneRotation
import R0067.PlaneEuler
import Mathlib.Algebra.BigOperators.Fin

/-!
Integrating a mod-two closed labelling on the square lattice. The square
with NE corner (x,y) receives the parity of downward segments strictly
to the left of x on row y. The first row and column of auxiliary square
coordinates include the exterior. No lattice vertices enter Euler's count.
-/

namespace R0067.Plane

open Finset

def angle (p q : Pt) : Dir :=
  if p.1 < q.1 then 0 else if p.1 > q.1 then 2 else if p.2 < q.2 then 1 else 3

theorem UnitStep.cases {p q : Pt} (h : UnitStep p q) :
    q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1) ∨
    p = (q.1 + 1, q.2) ∨ p = (q.1, q.2 + 1) := by
  simp only [UnitStep, Nat.dist] at h
  simp only [Prod.ext_iff]
  omega

theorem angle_unique {p q r : Pt} (h : UnitStep p q) (h' : UnitStep p r)
    (he : angle p q = angle p r) : q = r := by
  simp only [UnitStep, Nat.dist] at h h'
  simp only [Prod.ext_iff]
  unfold angle at he
  split_ifs at he <;> first | (exfalso; exact (by decide : ¬ _) he) | omega

theorem west_empty {q : Pt} {y : ℕ} : angle (0, y) q ≠ 2 := by
  unfold angle
  split_ifs <;> first | decide | omega

abbrev Flow := Pt → Dir → ZMod 2

structure Closed (w : Flow) : Prop where
  west : ∀ y, w (0,y) 2 = 0
  across : ∀ x y, w (x+1,y) 2 = w (x,y) 0
  down : ∀ x y, w (x,y+1) 3 = w (x,y) 1
  closed : ∀ p, ∑ i, w p i = 0

def square (w : Flow) (x y : ℕ) : ZMod 2 :=
  ∑ i ∈ range x, w (i,y) 3

theorem square_east (w : Flow) (x y : ℕ) :
    square w (x+1) y = square w x y + w (x,y) 3 :=
  sum_range_succ _ _

private theorem parity_four (a b c d : ZMod 2) :
    a + b + c + d = 0 → c + b = d + a := by
  revert a b c d
  decide

theorem Closed.square_north {w : Flow} (h : Closed w) (x y : ℕ) :
    square w x (y+1) = square w x y + w (x,y) 2 := by
  induction x with
  | zero => simp [square, h.west]
  | succ x ih =>
    have hc := h.closed (x,y)
    rw [Fin.sum_univ_four] at hc
    rw [square_east, ih, square_east, h.down, h.across, add_assoc,
      parity_four _ _ _ _ hc, ← add_assoc]

/-- The cell just clockwise of the indicated outgoing direction. -/
def corner (w : Flow) (p : Pt) (i : Dir) : ZMod 2 :=
  if i = 0 then square w (p.1+1) p.2
  else if i = 1 then square w (p.1+1) (p.2+1)
  else if i = 2 then square w p.1 (p.2+1)
  else square w p.1 p.2

private theorem parity_flip {a b c : ZMod 2} (h : a = b + c) : b = a + c := by
  rw [h, add_assoc, Kasteleyn.ZMod.two_add_self, add_zero]

theorem Closed.corner_inc {w : Flow} (h : Closed w) (p : Pt) (i : Dir) :
    corner w p (inc i) = corner w p i + w p i := by
  rcases p with ⟨x,y⟩
  fin_cases i
  · change square w (x+1) (y+1) = square w (x+1) y + w (x,y) 0
    rw [h.square_north, h.across]
  · change square w x (y+1) = square w (x+1) (y+1) + w (x,y) 1
    apply parity_flip
    rw [square_east, h.down]
  · change square w x y = square w x (y+1) + w (x,y) 2
    exact parity_flip (h.square_north _ _)
  · exact square_east _ _ _

/-- The two descriptions of the same square at opposite ends of a step. -/
theorem corner_step (w : Flow) {p q : Pt} (h : UnitStep p q) :
    corner w p (angle p q) = corner w q (inc (angle q p)) := by
  rcases h.cases with rfl | rfl | rfl | rfl <;>
    simp [angle, corner, inc, show (2 : Dir) + 1 = 3 by decide,
      show (3 : Dir) + 1 = 0 by decide, show (1 : Dir) + 1 = 2 by decide]

end R0067.Plane

#print axioms R0067.Plane.Closed.corner_inc
