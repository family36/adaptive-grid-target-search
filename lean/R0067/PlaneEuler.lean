import LeanPool.PlanarSeparator.PlanarSeparator.Cochain

/-!
A converse to the mod-two cochain argument of Lean Pool.  In a connected
rotation system with a dart, constructing the face potential of every
closed edge labelling suffices to prove the *equality* in Euler's formula.
-/

namespace R0067.Plane

open Finset Module PlanarSeparator Kasteleyn

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A potential along the oriented arcs is enough. Its value is unchanged
when the face walk goes round a corner. -/
def HasPotentials (R : RotationSystem G) : Prop :=
  ∀ c : G.Dart → ZMod 2, (∀ d, c d.symm = c d) →
    (∀ v, ∑ d with d.fst = v, c d = 0) →
    ∃ h : G.Dart → ZMod 2, (∀ d, h (R.rot d) = h d.symm) ∧
      ∀ d, h d + h d.symm = c d

theorem isPlane_of_potentials (R : RotationSystem G) (hc : G.Connected)
    (hd : Nonempty G.Dart) (hp : HasPotentials R) : R.IsPlane := by
  classical
  refine ⟨hc, ?_⟩
  let M := Map.ofRotation R
  let A := M.fibreSum M.vert
  obtain ⟨d₀⟩ := hd
  have hV : Nonempty V := ⟨d₀.fst⟩
  have hA : LinearMap.range A = Kasteleyn.sumZero V := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [Kasteleyn.mem_sumZero]
      change ∑ v, ∑ d with M.vert d = v, c (M.edge d) = 0
      rw [sum_fiberwise_of_maps_to (g := M.vert) (s := univ) (t := univ)
        (fun _ _ => mem_univ _)]
      rw [← sum_fiberwise_of_maps_to (g := M.edge) (s := univ) (t := univ)
        (fun _ _ => mem_univ _)]
      apply sum_eq_zero
      intro e _
      obtain ⟨d, rfl⟩ := M.edge_surjective e
      rw [M.filter_edge_eq, sum_pair (M.α_ne d).symm, M.edge_α, Kasteleyn.ZMod.two_add_self]
    · refine M.sumZero_le_range_fibreSum M.vert d₀.fst fun v => ?_
      have hs := (SimpleGraph.reachable_iff_reflTransGen _ _).1
        (hc.preconnected d₀.fst v)
      induction hs with
      | refl => exact .refl
      | @tail a b _ hab ih => exact ih.tail ⟨⟨(a, b), hab⟩, rfl, rfl⟩
  have hK : LinearMap.ker M.cob = Submodule.span (ZMod 2) {fun _ => 1} := by
    apply le_antisymm
    · intro h hh
      rw [Submodule.mem_span_singleton]
      have hconst : ∀ f f', h f = h f' := by
        apply R.face_const hc (g := h)
        intro d
        have := congrFun (LinearMap.mem_ker.1 hh) (M.edge d)
        rw [M.cob_edge, Pi.zero_apply] at this
        exact (Kasteleyn.ZMod.two_eq_of_add_eq_zero this).symm
      refine ⟨h (M.face d₀), funext fun f => ?_⟩
      simp [hconst (M.face d₀) f]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      funext e
      obtain ⟨d, rfl⟩ := M.edge_surjective e
      rw [M.cob_edge, Pi.zero_apply, Kasteleyn.ZMod.two_add_self]
  have hE : LinearMap.range M.cob = LinearMap.ker A := by
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      exact M.fibreSum_vert_cob h
    · intro c h
      obtain ⟨p, hr, he⟩ := hp (fun d => c (M.edge d))
        (fun d => congrArg c (M.edge_α d)) (fun v => congrFun (LinearMap.mem_ker.1 h) v)
      have hinv (d : G.Dart) : p (M.φ d) = p d :=
        (hr d.symm).trans (congrArg p d.symm_symm)
      have hquot : ∀ d d', M.φ.SameCycle d d' → p d = p d' := by
        intro d d' hdd
        obtain ⟨n, rfl⟩ := hdd.exists_nat_pow_eq
        clear hdd
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]
      let q : M.Face → ZMod 2 := Quotient.lift p hquot
      refine ⟨q, ?_⟩
      funext e
      obtain ⟨d, rfl⟩ := M.edge_surjective e
      rw [M.cob_edge]
      exact he d
  have ha := LinearMap.finrank_range_add_finrank_ker A
  have hb := LinearMap.finrank_range_add_finrank_ker M.cob
  have h1 : (fun _ : M.Face => (1 : ZMod 2)) ≠ 0 :=
    fun h => one_ne_zero (congrFun h (M.face d₀))
  rw [hA, Module.finrank_fintype_fun_eq_card] at ha
  rw [hE, hK, finrank_span_singleton h1, Module.finrank_fintype_fun_eq_card] at hb
  have hv := Kasteleyn.finrank_sumZero (X := V)
  have he := M.card_darts
  have hd' := G.dart_card_eq_twice_card_edges
  have hf : Fintype.card M.Face = Fintype.card R.Face := Fintype.card_congr (Equiv.refl _)
  omega

end
end R0067.Plane

#print axioms R0067.Plane.isPlane_of_potentials
