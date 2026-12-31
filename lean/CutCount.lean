import CutWords
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting the admissible descriptions

For either word, weight a switch by 2⁻²⁰. The sum over the possible first
letters of a nonempty tail contributes one unchanged letter and at most 128
changes. This is the generating function bound in §4.1, equation (13), evaluated recursively.
-/

open R0067
namespace Cutoff
noncomputable section

namespace Count

def candidates (α : Type) [Fintype α] [DecidableEq α] (m K : ℕ) : Finset (Fin m → α) :=
  Finset.univ.filter fun w => 1024 * switches (List.ofFn w) ≤ K

variable {α : Type} [Fintype α] [DecidableEq α]

private def q : ℝ := 1 / 1048576
private def factor : ℝ := 1 / 8192 + 1

private def weight {β : Type} [DecidableEq β] (l : List β) : ℝ := q ^ switches l

private theorem prepend (ha : Fintype.card α ≤ 129) (y : α) (l : List α) :
    ∑ x : α, weight (x :: y :: l) ≤ factor * weight (y :: l) := by
  have hcard : (Fintype.card α : ℝ) ≤ 129 := by exact_mod_cast ha
  calc
    _ = ∑ x : α, ((if x = y then 1 - q else 0) + q) * weight (y :: l) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = y <;> simp [weight, switches, h, pow_add]
    _ = (1 - q + (Fintype.card α : ℝ) * q) * weight (y :: l) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
      · unfold q factor
        linarith only [hcard]
      · unfold weight q
        positivity

private theorem total_succ (ha : Fintype.card α ≤ 129) (m : ℕ) :
    ∑ w : Fin (m + 1) → α, weight (List.ofFn w) ≤ 2 ^ 8 * factor ^ m := by
  induction m with
  | zero =>
    have hcard : (Fintype.card α : ℝ) ≤ 129 := by exact_mod_cast ha
    simp [List.ofFn_succ, weight, switches]
    linarith only [hcard]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1 + 1) => α)).sum_comp
        (fun w => weight (List.ofFn w)), Fintype.sum_prod_type_right]
    simp only [Fin.consEquiv_apply, List.ofFn_cons]
    calc
      _ ≤ ∑ w : Fin (m + 1) → α, factor * weight (List.ofFn w) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [List.ofFn_succ]
        exact prepend ha _ _
      _ = factor * ∑ w : Fin (m + 1) → α, weight (List.ofFn w) := by
        rw [Finset.mul_sum]
      _ ≤ factor * (2 ^ 8 * factor ^ m) :=
        mul_le_mul_of_nonneg_left ih (by unfold factor; positivity)
      _ = _ := by rw [pow_succ factor]; ring

private theorem total (ha : Fintype.card α ≤ 129) (m : ℕ) :
    ∑ w : Fin m → α, weight (List.ofFn w) ≤ 2 ^ 8 * factor ^ m := by
  cases m with
  | zero => norm_num [weight, switches, Fintype.card_fun]
  | succ m =>
    exact (total_succ ha m).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by unfold factor; norm_num) (Nat.le_succ m)) (by norm_num))

private theorem lower {m K : ℕ} {w : Fin m → α} (hw : w ∈ candidates α m K) :
    (2 : ℝ) ^ (-20 * K / 1024 : ℝ) ≤ weight (List.ofFn w) := by
  have hs : 1024 * (switches (List.ofFn w) : ℝ) ≤ K := by
    exact_mod_cast (Finset.mem_filter.mp hw).2
  calc
    _ ≤ (2 : ℝ) ^ ((-20 : ℝ) * (switches (List.ofFn w) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])
    _ = _ := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_neg (by norm_num)]
      norm_num [weight, q]

private theorem growth {m K : ℕ} (hm : m ≤ 16 * K) :
    factor ^ m ≤ (2 : ℝ) ^ ((K : ℝ) / 256) := by
  have hm' : (m : ℝ) ≤ 16 * K := by exact_mod_cast hm
  calc
    _ ≤ Real.exp (1 / 8192) ^ m :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp ((m : ℝ) * (1 / 8192)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((K : ℝ) / 512) := Real.exp_le_exp.mpr (by linarith only [hm'])
    _ = (Real.exp 1) ^ ((K : ℝ) / 512) := (Real.exp_one_rpow _).symm
    _ ≤ ((2 : ℝ) ^ (2 : ℕ)) ^ ((K : ℝ) / 512) :=
      Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num))
        (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num)]
      congr 1
      push_cast
      ring

/-- Either alphabet, including length zero and nonintegral K/1024. -/
theorem candidates_card {m K : ℕ} (ha : Fintype.card α ≤ 129)
    (hk : 1024 ≤ K) (hm : m ≤ 16 * K) :
    ((candidates α m K).card : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) / 32) := by
  have hk' : (1024 : ℝ) ≤ K := by exact_mod_cast hk
  apply le_of_mul_le_mul_right _
    (show 0 < (2 : ℝ) ^ (-20 * K / 1024 : ℝ) by positivity)
  calc
    _ = ∑ _ ∈ candidates α m K, (2 : ℝ) ^ (-20 * K / 1024 : ℝ) := by simp
    _ ≤ ∑ w ∈ candidates α m K, weight (List.ofFn w) := Finset.sum_le_sum fun _ => lower
    _ ≤ ∑ w : Fin m → α, weight (List.ofFn w) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by unfold weight q; positivity)
    _ ≤ 2 ^ 8 * factor ^ m := total ha m
    _ ≤ 2 ^ 8 * (2 : ℝ) ^ ((K : ℝ) / 256) :=
      mul_le_mul_of_nonneg_left (growth hm) (by positivity)
    _ = (2 : ℝ) ^ (8 + (K : ℝ) / 256) := by
      rw [Real.rpow_add (by norm_num)]
      norm_num
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hk'])

end Count

/-- The partition alone fixes the family. Repeated images count only once. -/
def families {n R : ℕ} (K : ℕ) (f : Cell n → Fin R) : Finset (Fin K → Finset (Cell n)) :=
  ((Count.candidates (Option (Fin 128)) R K) ×ˢ (Count.candidates (Fin 128) K K)).image
    fun p j => safe f p.1 (p.2 j)

theorem families_card {n R K : ℕ} (f : Cell n → Fin R) (hk : 2 ^ 56 ≤ K) (hr : R ≤ 16 * K) :
    ((families K f).card : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) / 16) := by
  have hk' : 1024 ≤ K := le_trans (by norm_num) hk
  have hw := Count.candidates_card (α := Option (Fin 128)) (by simp) hk' hr
  have ht := Count.candidates_card (α := Fin 128) (by simp) hk' (show K ≤ 16 * K by omega)
  calc
    _ ≤ ((Count.candidates (Option (Fin 128)) R K).card : ℝ) *
        (Count.candidates (Fin 128) K K).card := by
      norm_cast
      rw [← Finset.card_product]
      exact Finset.card_image_le
    _ ≤ (2 : ℝ) ^ ((K : ℝ) / 32) * (2 : ℝ) ^ ((K : ℝ) / 32) :=
      mul_le_mul hw ht (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring

theorem families_small {n R K : ℕ} (f : Cell n → Fin R) (D : Fin K → Finset (Cell n))
    (hD : D ∈ families K f) (j : Fin K) : 8 * (D j).card ≤ n ^ 2 := by
  obtain ⟨⟨w, t⟩, _, rfl⟩ := Finset.mem_image.mp hD
  change 8 * (safe f w (t j)).card ≤ n ^ 2
  unfold safe
  split
  · assumption
  · simp

theorem families_cover {n R K : ℕ} {f : Cell n → Fin R} {xs : Fin K → Cell n}
    (h : Describes f xs) : ∃ D ∈ families K f, ∀ j, xs j ∈ D j := by
  obtain ⟨w, t, hw, ht, hx⟩ := h
  refine ⟨fun j => safe f w (t j), Finset.mem_image.mpr ⟨(w, t), ?_, rfl⟩, hx⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩

end
end Cutoff
