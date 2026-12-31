import R0067.Spec
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Balanced square blocks with an arbitrary number of strips

Coordinates are zero-based. A cut at j separates squares j-1 and j, so the
blocks are half-open intervals of lattice indices. The first n mod m strips
receive one extra square. The block labels traverse alternate rows backwards.
-/

namespace R0067

noncomputable section

/-- The number of nonempty strips in one coordinate of the ambient square. -/
class Scale (n : ℕ) where
  size : ℕ
  pos : 0 < size
  le : size ≤ n

def m (n : ℕ) [Scale n] : ℕ := Scale.size (n := n)

variable {n d : ℕ} [Scale n]

theorem m_pos (_hn : 2 ^ 40 ≤ n) : 0 < m n := Scale.pos (n := n)
theorem m_le (_hn : 2 ^ 40 ≤ n) : m n ≤ n := Scale.le (n := n)

namespace Partition

def cut (n : ℕ) [Scale n] (i : ℕ) : ℕ := i * (n / m n) + min i (n % m n)

def width (n : ℕ) [Scale n] (i : ℕ) : ℕ := n / m n + if i < n % m n then 1 else 0

@[simp] theorem cut_zero (n : ℕ) [Scale n] : cut n 0 = 0 := by simp [cut]

theorem cut_last (hn : 2 ^ 40 ≤ n) : cut n (m n) = n := by
  have hr := Nat.mod_lt n (m_pos hn)
  simp only [cut, min_eq_right hr.le, Nat.div_add_mod]

theorem cut_succ (n : ℕ) [Scale n] (i : ℕ) : cut n (i + 1) = cut n i + width n i := by
  simp only [cut, width, Nat.succ_mul]
  split <;> omega

theorem cut_mono (n : ℕ) [Scale n] : Monotone (cut n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [cut_succ]
  exact Nat.le_add_right _ _

theorem width_pos (hn : 2 ^ 40 ≤ n) (i : ℕ) : 0 < width n i := by
  have hdiv := Nat.div_pos (m_le hn) (m_pos hn)
  exact lt_of_lt_of_le hdiv (Nat.le_add_right _ _)

theorem cut_strictMono (hn : 2 ^ 40 ≤ n) : StrictMono (cut n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [cut_succ]
  exact Nat.lt_add_of_pos_right (width_pos hn i)

private theorem last_upper (hn : 2 ^ 40 ≤ n) (x : Fin n) :
    x.val < cut n (m n - 1 + 1) := by
  rw [Nat.sub_add_cancel (m_pos hn), cut_last hn]
  exact x.isLt

private theorem upper_exists (hn : 2 ^ 40 ≤ n) (x : Fin n) :
    ∃ i, x.val < cut n (i + 1) :=
  ⟨_, last_upper hn x⟩

/-- Locate the first interval whose upper endpoint is past x. -/
def piece (hn : 2 ^ 40 ≤ n) (x : Fin n) : Fin (m n) :=
  ⟨Nat.find (upper_exists hn x),
    lt_of_le_of_lt (Nat.find_min' (upper_exists hn x) (last_upper hn x))
      (Nat.sub_lt (m_pos hn) (by decide))⟩

theorem piece_eq_iff (hn : 2 ^ 40 ≤ n) (x : Fin n) (i : Fin (m n)) :
    piece hn x = i ↔ cut n i.val ≤ x.val ∧ x.val < cut n (i.val + 1) := by
  rw [Fin.ext_iff]
  change Nat.find (upper_exists hn x) = i.val ↔ _
  rw [Nat.find_eq_iff]
  constructor
  · rintro ⟨hu, hl⟩
    refine ⟨?_, hu⟩
    by_cases hi : i.val = 0
    · simp [hi]
    · have h := hl (i.val - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact le_of_not_gt h
  · rintro ⟨hl, hu⟩
    exact ⟨hu, fun j hj => not_lt_of_ge ((cut_mono n hj).trans hl)⟩

theorem piece_bounds (hn : 2 ^ 40 ≤ n) (x : Fin n) :
    cut n (piece hn x).val ≤ x.val ∧ x.val < cut n ((piece hn x).val + 1) :=
  (piece_eq_iff hn x _).mp rfl

theorem piece_mono (hn : 2 ^ 40 ≤ n) : Monotone (piece hn) := by
  intro x y hxy
  by_contra! h
  have hc := cut_mono n (show (piece hn y).val + 1 ≤ (piece hn x).val from h)
  exact ((piece_bounds hn y).2.not_ge (hc.trans ((piece_bounds hn x).1.trans hxy)))

/-- A positive unit step that changes its strip crosses exactly one cut. -/
theorem piece_cross (hn : 2 ^ 40 ≤ n) {x y : Fin n} (hxy : x.val + 1 = y.val)
    (hne : piece hn x ≠ piece hn y) :
    (piece hn x).val + 1 = (piece hn y).val ∧ cut n (piece hn y).val = y.val := by
  have hlt : piece hn x < piece hn y :=
    lt_of_le_of_ne (piece_mono hn (show x ≤ y by omega)) hne
  have hc := cut_mono n (show (piece hn x).val + 1 ≤ (piece hn y).val from hlt)
  have hx := (piece_bounds hn x).2
  have hy := (piece_bounds hn y).1
  exact ⟨(cut_strictMono hn).injective (by omega), by omega⟩

theorem piece_dist_le (hn : 2 ^ 40 ≤ n) {x y : Fin n} (h : Nat.dist x.val y.val ≤ 1) :
    Nat.dist (piece hn x).val (piece hn y).val ≤ Nat.dist x.val y.val := by
  by_cases he : piece hn x = piece hn y
  · simp [he]
  have hne : x ≠ y := fun h => he (congrArg (piece hn) h)
  unfold Nat.dist at *
  rcases (show x.val + 1 = y.val ∨ y.val + 1 = x.val by omega) with hxy | hyx
  · have := (piece_cross hn hxy he).1
    omega
  · have := (piece_cross hn hyx (Ne.symm he)).1
    omega

theorem piece_card (hn : 2 ^ 40 ≤ n) (i : Fin (m n)) :
    (Finset.univ.filter fun x => piece hn x = i).card = width n i.val := by
  let interval := Finset.Ico (cut n i.val) (cut n (i.val + 1))
  have h : (Finset.univ.filter fun x => piece hn x = i).card = interval.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_Ico.mpr ((piece_eq_iff hn x i).mp (Finset.mem_filter.mp hx).2)
    · exact fun _ _ _ _ he => Fin.ext he
    · intro j hj
      have hbounds := Finset.mem_Ico.mp hj
      have hjn : j < n := lt_of_lt_of_le hbounds.2 ((cut_mono n i.isLt).trans_eq (cut_last hn))
      refine ⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (piece_eq_iff hn _ _).mpr hbounds
  rw [h]
  simp [interval, cut_succ]

/-- The two lattice points immediately on opposite sides of an internal cut. -/
theorem cut_pair (hn : 2 ^ 40 ≤ n) {i j : Fin (m n)} (hij : i.val + 1 = j.val) :
    ∃ x y, piece hn x = i ∧ piece hn y = j ∧ x.val + 1 = y.val := by
  have hlo := cut_strictMono hn (show i.val < j.val from hij.le)
  have hhi := cut_strictMono hn (show j.val < j.val + 1 from Nat.lt_succ_self _)
  have hlast := (cut_strictMono hn j.isLt).trans_eq (cut_last hn)
  refine ⟨⟨cut n j.val - 1, by omega⟩, ⟨cut n j.val, hlast⟩, ?_, ?_, ?_⟩
  · rw [piece_eq_iff, hij]
    exact ⟨by dsimp; omega, by dsimp; omega⟩
  · exact (piece_eq_iff hn _ _).mpr ⟨le_rfl, hhi⟩
  · exact Nat.sub_add_cancel (by omega)

private theorem piece_pair (hn : 2 ^ 40 ≤ n) {i j : Fin (m n)}
    (hij : Nat.dist i.val j.val ≤ 1) :
    ∃ x y, piece hn x = i ∧ piece hn y = j ∧ Nat.dist x.val y.val = Nat.dist i.val j.val := by
  unfold Nat.dist at *
  rcases (show i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val by omega) with rfl | h | h
  · have hpos : 0 < (Finset.univ.filter fun x => piece hn x = i).card := by
      rw [piece_card]
      exact width_pos hn _
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have he := (Finset.mem_filter.mp hx).2
    exact ⟨x, x, he, he, by omega⟩
  · obtain ⟨x, y, hx, hy, hs⟩ := cut_pair hn h
    exact ⟨x, y, hx, hy, by omega⟩
  · obtain ⟨y, x, hy, hx, hs⟩ := cut_pair hn h
    exact ⟨x, y, hx, hy, by omega⟩

private def reflectRows (p : Cell d) : Cell d :=
  (p.1, if p.1.val % 2 = 0 then p.2 else p.2.rev)

private theorem reflectRows_twice : Function.Involutive (reflectRows (d := d)) := by
  rintro ⟨r, c⟩
  by_cases hr : r.val % 2 = 0 <;> simp [reflectRows, hr]

/-- Rank in the alternating row order, including the row-end turns. -/
def snake (d : ℕ) : Cell d ≃ Fin (d ^ 2) :=
  (reflectRows_twice.toPerm _).trans (finProdFinEquiv.trans (finCongr (sq d).symm))

theorem snake_val (p : Cell d) : (snake d p).val =
    (if p.1.val % 2 = 0 then p.2.val else d - (p.2.val + 1)) + d * p.1.val := by
  change (reflectRows p).2.val + d * (reflectRows p).1.val = _
  simp only [reflectRows]
  split <;> rfl

theorem snake_adj {p q : Cell d} (he : (snake d p).val + 1 = (snake d q).val) :
    Adj p q := by
  rw [snake_val, snake_val] at he
  have hlo : p.1.val ≤ q.1.val := by
    by_contra! h
    have hm := Nat.mul_le_mul_left d h
    rw [Nat.mul_succ] at hm
    split_ifs at he <;> omega
  have hhi : q.1.val ≤ p.1.val + 1 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left d h
    rw [Nat.mul_succ, Nat.mul_succ] at hm
    split_ifs at he <;> omega
  simp only [Adj, Nat.dist]
  rcases (show q.1.val = p.1.val ∨ q.1.val = p.1.val + 1 by omega) with hr | hr
  · rw [hr] at he
    split_ifs at he <;> omega
  · rw [hr, Nat.mul_succ] at he
    split_ifs at he <;> omega

theorem consecutive_adj {u v : Fin (d ^ 2)} (he : u.val + 1 = v.val) :
    Adj ((snake d).symm u) ((snake d).symm v) := by
  apply snake_adj
  simpa only [Equiv.apply_symm_apply] using he

end Partition

open Partition

/-- Block of a square, numbered by the fixed spatial order. -/
def block (hn : 2 ^ 40 ≤ n) (x : Cell n) : Fin (m n ^ 2) :=
  snake (m n) (piece hn x.1, piece hn x.2)

@[simp] theorem block_coords (hn : 2 ^ 40 ≤ n) (x : Cell n) :
    (snake (m n)).symm (block hn x) = (piece hn x.1, piece hn x.2) :=
  (snake (m n)).symm_apply_apply _

theorem block_adj (hn : 2 ^ 40 ≤ n) {x y : Cell n} (ha : Adj x y)
    (hne : block hn x ≠ block hn y) :
    Adj ((snake (m n)).symm (block hn x)) ((snake (m n)).symm (block hn y)) := by
  rw [block_coords, block_coords]
  unfold Adj at ha
  have h₁ := piece_dist_le hn (show Nat.dist x.1.val y.1.val ≤ 1 by omega)
  have h₂ := piece_dist_le hn (show Nat.dist x.2.val y.2.val ≤ 1 by omega)
  simp only [Adj]
  by_contra! h
  apply hne
  unfold block
  apply congrArg (snake (m n))
  unfold Nat.dist at *
  simp only [Prod.ext_iff, Fin.ext_iff]
  omega

theorem block_eq_iff (hn : 2 ^ 40 ≤ n) (x : Cell n) (u : Fin (m n ^ 2)) :
    block hn x = u ↔ piece hn x.1 = ((snake (m n)).symm u).1 ∧
      piece hn x.2 = ((snake (m n)).symm u).2 := by
  rw [block, ← Equiv.eq_symm_apply, Prod.ext_iff]

theorem block_card (hn : 2 ^ 40 ≤ n) (u : Fin (m n ^ 2)) :
    (Finset.univ.filter fun x : Cell n => block hn x = u).card =
      width n ((snake (m n)).symm u).1.val * width n ((snake (m n)).symm u).2.val := by
  let p := (snake (m n)).symm u
  have he : (Finset.univ.filter fun x : Cell n => block hn x = u) =
      (Finset.univ.filter fun i => piece hn i = p.1) ×ˢ
      (Finset.univ.filter fun j => piece hn j = p.2) := by
    ext x
    simp [block_eq_iff, p]
  rw [he, Finset.card_product, piece_card, piece_card]

theorem block_nonempty (hn : 2 ^ 40 ≤ n) (u : Fin (m n ^ 2)) :
    ∃ x : Cell n, block hn x = u := by
  have h : 0 < (Finset.univ.filter fun x : Cell n => block hn x = u).card := by
    rw [block_card]
    exact Nat.mul_pos (width_pos hn _) (width_pos hn _)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Consecutive labels share an actual edge between lattice squares. -/
theorem consecutive_touch (hn : 2 ^ 40 ≤ n) {u v : Fin (m n ^ 2)}
    (he : u.val + 1 = v.val) :
    ∃ x y, block hn x = u ∧ block hn y = v ∧ Adj x y := by
  let p := (snake (m n)).symm u
  let q := (snake (m n)).symm v
  have ha : Adj p q := consecutive_adj he
  unfold Adj at ha
  obtain ⟨x₁, y₁, hx₁, hy₁, h₁⟩ := piece_pair hn (show Nat.dist p.1.val q.1.val ≤ 1 by omega)
  obtain ⟨x₂, y₂, hx₂, hy₂, h₂⟩ := piece_pair hn (show Nat.dist p.2.val q.2.val ≤ 1 by omega)
  refine ⟨(x₁, x₂), (y₁, y₂), (block_eq_iff hn _ _).mpr ⟨hx₁, hx₂⟩,
    (block_eq_iff hn _ _).mpr ⟨hy₁, hy₂⟩, ?_⟩
  simpa only [Adj, h₁, h₂] using ha

end
end R0067
