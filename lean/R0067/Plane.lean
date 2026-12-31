import R0067.PlaneFlow

/-!
# Planarity of a lattice drawing after removing subdivision points

The separator is applied only to the compressed graph. Each of its darts
carries a simple unit walk in the doubled lattice (see `Paths`). Walking
along either side of such an arc preserves the value of the adjacent
square, including at bends. This gives face potentials on the compressed
graph and hence Euler's equality with its own vertex and edge counts.
-/

namespace R0067.Plane.Paths

open Kasteleyn

noncomputable section

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (t : Paths G)

def sideValue (w : Flow) (d : G.Dart) : ZMod 2 :=
  corner w (t.pos d.fst) (t.firstDir d)

theorem turn_corner {c : G.Dart → ZMod 2} (hw : Closed (t.liftFlow c)) (p : Pt) (i : Dir) :
    corner (t.liftFlow c) p (turn (t.busy p) i) =
      corner (t.liftFlow c) p (inc i) := by
  apply turn_value
  intro j hj
  rw [hw.corner_inc, t.liftFlow_zero c hj, add_zero]

/-- The square on the right of the first segment and that on the right
of any subsequent segment receive the same value. -/
theorem follow_side {c : G.Dart → ZMod 2} (hw : Closed (t.liftFlow c))
    {d : G.Dart} {x y : Pt} (h : t.Depart d x y) :
    t.sideValue (t.liftFlow c) d = corner (t.liftFlow c) x (angle x y) := by
  refine t.linked d (fun p q =>
    t.sideValue (t.liftFlow c) d = corner (t.liftFlow c) p (angle p q)) ?_ ?_ x y h
  · intro q hq
    rw [sideValue, t.firstDir_spec hq]
  · intro p q r a b hq ih
    rw [ih, corner_step _ a.step, ← t.turn_corner hw q, t.turn_inside a b hq]

theorem reverse_side {c : G.Dart → ZMod 2} (hw : Closed (t.liftFlow c)) (d : G.Dart) :
    t.sideValue (t.liftFlow c) d.symm =
      corner (t.liftFlow c) (t.pos d.fst) (inc (t.firstDir d)) := by
  obtain ⟨q,hq⟩ := t.exists_out d
  rw [t.follow_side hw hq.rev, corner_step _ hq.rev.step, t.firstDir_spec hq]

variable [DecidableEq V]

theorem potentials (R : RotationSystem G)
    (hr : ∀ d, t.firstDir (R.rot d) = turn (occupied t.firstDir d.fst) (t.firstDir d)) :
    HasPotentials R := by
  intro c hc hv
  have hw := t.liftFlow_closed c hc hv
  refine ⟨t.sideValue (t.liftFlow c), ?_, ?_⟩
  · intro d
    rw [t.reverse_side hw, sideValue, R.fst_rot, hr, ← t.busy_vertex, t.turn_corner hw]
  · intro d
    rw [t.reverse_side hw, sideValue, hw.corner_inc, t.liftFlow_eq c (t.firstDir_uses d),
      ← add_assoc, Kasteleyn.ZMod.two_add_self, zero_add]

include t in
/-- The lattice can be arbitrarily fine. The rotation and Euler equality
refer to the given simple graph, including bridges and vertices of degree one. -/
theorem isPlane (hc : G.Connected) (hd : Nonempty G.Dart) :
    ∃ R : RotationSystem G, R.IsPlane := by
  obtain ⟨R, hr⟩ := exists_rotation t.firstDir t.firstDir_inj
  exact ⟨R, isPlane_of_potentials R hc hd (t.potentials R hr)⟩

end
end R0067.Plane.Paths

#check R0067.Plane.Paths.isPlane
#print axioms R0067.Plane.Paths.isPlane
