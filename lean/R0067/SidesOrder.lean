import R0067.ArcsBase
import R0067.SidesCoordinates

/-!
# Vertices on an individual coarse side

The corner endpoints and the crossings sorted by key are exactly the
compressed vertices whose positions are on this segment. The key differs
from the sum of the doubled coordinates by the same constant at each crossing.
-/

namespace R0067.Compressed.SideArc

open Plane Partition

variable {n : ℕ} [Scale n] {u : Cell n} {p : List (Cell n)} {x y : Cell (m n + 1)}

def Inside (a b q : Pt) : Prop :=
  a.1 ≤ q.1 ∧ q.1 ≤ b.1 ∧ a.2 ≤ q.2 ∧ q.2 ≤ b.2

def Axis (n : ℕ) [Scale n] (a b : Pt) : Prop :=
  (∃ i : Fin (m n + 1), a.1 = 2 * cut n i.val ∧ b.1 = a.1) ∨
  (∃ j : Fin (m n + 1), a.2 = 2 * cut n j.val ∧ b.2 = a.2)

private theorem cross_inside (hn : 2 ^ 40 ≤ n) (hxy : Side x y) {e : Edge n}
    (ha : Adj e.1 e.2) (hb : block hn e.1 ≠ block hn e.2) :
    Along (coarse hn) x y e ↔ Inside (corner n x) (corner n y) (mid e) := by
  have hne : piece hn e.1.1 ≠ piece hn e.2.1 ∨ piece hn e.1.2 ≠ piece hn e.2.2 := by
    by_contra! h
    exact hb (congrArg (snake (m n)) (Prod.ext h.1 h.2))
  simp only [Along, CornerOf, coarse, block_coords, Inside, corner, mid]
  rcases hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hm := side_mid_iff hn _ _ _ _ x.1.val x.2.val ha hne
    rw [← h₁, ← h₂]
    omega
  · have hm := side_mid_iff hn e.1.2 e.2.2 e.1.1 e.2.1 x.2.val x.1.val
      (by rw [add_comm]; exact ha) hne.symm
    rw [← h₁, ← h₂]
    omega

private theorem corner_inside (hn : 2 ^ 40 ≤ n) (hxy : Side x y) (z : Cell (m n + 1)) :
    Inside (corner n x) (corner n y) (corner n z) ↔ z = x ∨ z = y := by
  simp only [Inside, corner, Nat.mul_le_mul_left_iff (by decide : 0 < 2),
    (cut_strictMono hn).le_iff_le, Prod.ext_iff, Fin.ext_iff]
  unfold Side at hxy
  omega

private theorem center_outside (hxy : Side x y) (v : Cell n) :
    ¬ Inside (corner n x) (corner n y) (center v) := by
  simp only [Inside, corner, center]
  rcases hxy with ⟨_, he⟩ | ⟨he, _⟩ <;> rw [he] <;> omega

theorem side_mem (hn : 2 ^ 40 ≤ n) (hc : (u :: p).IsChain Adj) (hxy : Side x y)
    (v : Points hn u p) :
    v ∈ side (coarse hn) (crossings (block hn) u p) x y ↔
      Inside (corner n x) (corner n y) (pos hn u p v) := by
  rw [mem_side]
  rcases v with z | e | b
  · simp [cross, pos, corner_inside hn hxy]
  · obtain ⟨he, hb⟩ := mem_crossings.mp e.property
    simpa [cross, pos] using cross_inside hn hxy (Segment.edges_adj hc he) hb
  · cases b <;> simp [cross, pos, center_outside hxy]

private def weight (q : Pt) := q.1 + q.2

private theorem interior_sorted (hn : 2 ^ 40 ≤ n) (u : Cell n) (p : List (Cell n))
    (x y : Cell (m n + 1)) :
    ((interior (coarse hn) (crossings (block hn) u p) x y).map (cross (m n))).Pairwise
      (fun a b => weight (pos hn u p a) ≤ weight (pos hn u p b)) := by
  rw [List.pairwise_map]
  unfold interior
  refine (List.pairwise_mergeSort (le := fun a b : Crossing (crossings (block hn) u p) =>
    decide (key a.val ≤ key b.val)) ?_ ?_ _).imp ?_
  · intro a b c h₁ h₂
    exact decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  · intro a b hab
    have h := of_decide_eq_true hab
    simp only [weight, pos, mid, cross]
    unfold key at h
    omega

private theorem side_sorted (hn : 2 ^ 40 ≤ n) (hc : (u :: p).IsChain Adj) (hxy : Side x y) :
    (side (coarse hn) (crossings (block hn) u p) x y).Pairwise
      (fun a b => weight (pos hn u p a) ≤ weight (pos hn u p b)) := by
  rw [side, List.pairwise_cons, List.pairwise_append]
  refine ⟨?_, interior_sorted hn u p x y, by simp, ?_⟩
  · intro v hv
    have h := (side_mem hn hc hxy v).mp (List.mem_cons_of_mem _ hv)
    exact Nat.add_le_add h.1 h.2.2.1
  · intro v hv w hw
    obtain rfl := List.mem_singleton.mp hw
    have h := (side_mem hn hc hxy v).mp
      (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
    exact Nat.add_le_add h.2.1 h.2.2.2

private theorem consecutive_bound {α : Type} {l : List α} {a b v : α} {f : α → ℕ}
    (hs : l.Pairwise (fun x y => f x ≤ f y)) (hab : [a,b] <:+: l) (hv : v ∈ l) :
    f v ≤ f a ∨ f b ≤ f v := by
  obtain ⟨l, r, rfl⟩ := hab
  rw [List.append_assoc] at hs hv
  obtain ⟨_, hrs, hlr⟩ := List.pairwise_append.mp hs
  rcases List.mem_append.mp hv with hv | hv
  · exact .inl (hlr _ hv _ (by simp))
  · simp only [List.cons_append, List.nil_append] at hrs hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .inl le_rfl
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .inr le_rfl
    exact .inr ((List.pairwise_cons.mp (List.pairwise_cons.mp hrs).2).1 v hv)

theorem pair_bounds (hn : 2 ^ 40 ≤ n) (hc : (u :: p).IsChain Adj)
    (hi : Function.Injective (pos hn u p)) {a b : Points hn u p} (hab : sidePair hn u p a b) :
    Axis n (pos hn u p a) (pos hn u p b) ∧
    (pos hn u p a).1 ≤ (pos hn u p b).1 ∧ (pos hn u p a).2 ≤ (pos hn u p b).2 ∧
    ∀ v, Inside (pos hn u p a) (pos hn u p b) (pos hn u p v) → v = a ∨ v = b := by
  obtain ⟨x, y, hxy, hpair⟩ := hab
  have ha := (side_mem hn hc hxy a).mp (hpair.sublist.subset (by simp))
  have hb := (side_mem hn hc hxy b).mp (hpair.sublist.subset (by simp))
  have hs := side_sorted hn hc hxy
  have hw := (List.pairwise_cons.mp (hs.sublist hpair.sublist)).1 b (by simp)
  unfold weight at hw
  have haxis : Axis n (pos hn u p a) (pos hn u p b) := by
    simp only [Inside, corner] at ha hb
    rcases hxy with ⟨_, he⟩ | ⟨he, _⟩
    · rw [he] at ha hb
      exact .inr ⟨y.2, by omega, by omega⟩
    · rw [he] at ha hb
      exact .inl ⟨y.1, by omega, by omega⟩
  refine ⟨haxis, ?_, ?_, ?_⟩
  · rcases haxis with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> omega
  · rcases haxis with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> omega
  · intro v hv
    have hm : v ∈ side (coarse hn) (crossings (block hn) u p) x y := by
      apply (side_mem hn hc hxy v).mpr
      unfold Inside at *
      omega
    have h := consecutive_bound hs hpair hm
    unfold weight at h
    unfold Inside at hv
    rcases h with h | h
    · exact .inl (hi (Prod.ext (by omega) (by omega)))
    · exact .inr (hi (Prod.ext (by omega) (by omega)))

end R0067.Compressed.SideArc
