import R0067.Partition

/-!
# Coordinates of square-grid crossings on doubled cut lines

The center of a square with index x has coordinate 2x+1. The midpoint
coordinate for adjacent squares x and y is x+y+1. The following tests
cover both possible directions of the crossing.
-/

namespace R0067.Compressed

open Partition

variable {n : ℕ} [Scale n]

theorem lt_cut_iff (hn : 2 ^ 40 ≤ n) (x : Fin n) (i : ℕ) :
    x.val < cut n i ↔ (piece hn x).val < i := by
  constructor
  · intro hh
    by_contra! hi
    exact hh.not_ge ((cut_mono n hi).trans (piece_bounds hn x).1)
  · intro hi
    exact (piece_bounds hn x).2.trans_le (cut_mono n hi)

theorem fixed_mid_iff (hn : 2 ^ 40 ≤ n) (x y : Fin n) (i : ℕ)
    (hxy : Nat.dist x.val y.val ≤ 1) :
    x.val + y.val + 1 = 2 * cut n i ↔
      piece hn x ≠ piece hn y ∧
      (i = (piece hn x).val ∨ i = (piece hn x).val + 1) ∧
      (i = (piece hn y).val ∨ i = (piece hn y).val + 1) := by
  have hx := lt_cut_iff hn x i
  have hy := lt_cut_iff hn y i
  have hd := piece_dist_le hn hxy
  unfold Nat.dist at *
  omega

theorem varying_mid_iff (hn : 2 ^ 40 ≤ n) (x : Fin n) (i : ℕ) :
    2 * cut n i ≤ x.val + x.val + 1 ∧ x.val + x.val + 1 ≤ 2 * cut n (i + 1) ↔
      (piece hn x).val = i := by
  have hx := lt_cut_iff hn x i
  have hy := lt_cut_iff hn x (i + 1)
  omega

/-- Along one coordinate the side spans a single strip. The constant
coordinate must be the cut common to the two crossed strips. -/
theorem side_mid_iff (hn : 2 ^ 40 ≤ n) (a b c d : Fin n) (i j : ℕ)
    (ha : Nat.dist a.val b.val + Nat.dist c.val d.val = 1)
    (hb : piece hn a ≠ piece hn b ∨ piece hn c ≠ piece hn d) :
    (2 * cut n i ≤ a.val + b.val + 1 ∧ a.val + b.val + 1 ≤ 2 * cut n (i + 1) ∧
      c.val + d.val + 1 = 2 * cut n j) ↔
      ((piece hn a).val = i ∧ (piece hn b).val = i ∧
        (j = (piece hn c).val ∨ j = (piece hn c).val + 1) ∧
        (j = (piece hn d).val ∨ j = (piece hn d).val + 1)) := by
  rw [fixed_mid_iff hn _ _ _ (show Nat.dist c.val d.val ≤ 1 by omega)]
  by_cases he : a = b
  · subst b
    have hm := varying_mid_iff hn a i
    omega
  · have he' : c = d := by unfold Nat.dist at ha; omega
    subst d
    omega

end R0067.Compressed
