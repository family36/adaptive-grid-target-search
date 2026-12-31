import CutParams

/-! Choice of a square grid for the shift average. -/

open R0067
namespace Cutoff

structure Size (n K b d : ℕ) : Prop where
  bp : 0 < b
  dp : 0 < d
  fits : n + b ≤ d * b
  large : 2^40 ≤ d * b
  cells : (d+1)^2 + 2 ≤ 16*K
  area : K * b^2 ≤ n^2

variable {n K : ℕ} {δ : ℝ}

/-- Relax the upper bound on K only to control the rounding of the side. -/
private theorem side_lower (h : Params n K δ) (hn : 2^64 ≤ n) :
    2 * Real.sqrt K ≤ n := by
  have hn' : (2:ℝ)^51 ≤ n := by
    exact_mod_cast (show 2^51 ≤ n by omega)
  have hbase : (1:ℝ) ≤ 2^49 * n := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h.n_pos
    exact one_le_mul_of_one_le_of_one_le (by norm_num) hn1
  have hexp : 1 / (1 + δ) ≤ 1 := by
    have := h.δ_pos
    exact (div_le_iff₀ (by positivity : 0 < 1 + δ)).2 (by linarith)
  have hk : (K:ℝ) ≤ 2^49 * n := by
    exact h.K_le.trans ((Real.rpow_le_rpow_of_exponent_le hbase hexp).trans_eq
      (Real.rpow_one _))
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    (2:ℝ)^2 * K ≤ 2^2 * (2^49 * n) := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = 2^51 * (n:ℝ) := by ring
    _ ≤ (n:ℝ) * n := mul_le_mul_of_nonneg_right hn' (by positivity)
    _ = (n:ℝ)^2 := (sq _).symm

private theorem cell_count {b : ℕ} (hk : 2^56 ≤ K) (hb : 0 < b)
    (hside : (n:ℝ) ≤ 2 * Real.sqrt K * b) :
    (n / b + 2 + 1)^2 + 2 ≤ 16*K := by
  have hk9 : (9:ℝ) ≤ K := by exact_mod_cast (show 9 ≤ K by omega)
  have hs : 3 ≤ Real.sqrt K :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have hdiv : ((n / b : ℕ):ℝ) ≤ 2 * Real.sqrt K := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < b by positivity)
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self n b) hside
  have hu : ((n / b : ℕ):ℝ) + 2 + 1 ≤ 3 * Real.sqrt K := by linarith
  have hc := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hc
  have : (((n / b : ℕ):ℝ) + 2 + 1)^2 + 2 ≤ 16 * (K:ℝ) := by linarith
  exact_mod_cast this

private theorem length_bound {b : ℕ} (h : Params n K δ)
    (hside : (n:ℝ) ≤ 2 * Real.sqrt K * b) :
    2^51 * limit n K δ ≤ (b:ℝ) * (K:ℝ)^2 := by
  have hk1 : (1:ℝ) ≤ K := by
    have := h.K_large
    exact_mod_cast (show 1 ≤ K by omega)
  have hk : (K:ℝ) ^ (1 + δ) ≤ (K:ℝ) * Real.sqrt K := by
    rw [Real.rpow_add (by linarith : (0:ℝ) < K), Real.rpow_one, Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 h.δ_le)
      (by positivity)
  calc
    2^51 * limit n K δ = (n:ℝ) * ((K:ℝ) ^ (1 + δ)) / 2 := by
      unfold limit
      norm_num
      ring
    _ ≤ (2 * Real.sqrt K * b) * ((K:ℝ) * Real.sqrt K) / 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul hside hk (by positivity)
        (by positivity)) (by norm_num)
    _ = (b:ℝ) * K * (Real.sqrt K)^2 := by ring
    _ = (b:ℝ) * (K:ℝ)^2 := by rw [Real.sq_sqrt (by positivity)]; ring

/-- Pad the grid to a square. The two extra rows and columns accommodate every shift. -/
theorem sizes (h : Params n K δ) : ∃ b d, Size n K b d ∧
    2^51 * limit n K δ ≤ (b : ℝ) * (K : ℝ)^2 := by
  have hn : 2^64 ≤ n := by
    apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).1
    rw [← pow_mul]
    exact h.n_large
  have hk : (0:ℝ) < K := by
    have := h.K_large
    exact_mod_cast (show 0 < K by omega)
  have hs := Real.sqrt_pos_of_pos hk
  have hm : 2 ≤ (n:ℝ) / Real.sqrt K := (le_div_iff₀ hs).2 (side_lower h hn)
  let b := ⌊(n:ℝ) / Real.sqrt K⌋₊
  have hb : 0 < b := Nat.floor_pos.2 (by linarith)
  have hlow : (n:ℝ) ≤ 2 * Real.sqrt K * b := by
    have hf : (n:ℝ) / Real.sqrt K < (b:ℝ) + 1 := Nat.lt_floor_add_one _
    have hu : (n:ℝ) / Real.sqrt K ≤ 2 * b := by linarith
    exact ((div_le_iff₀ hs).1 hu).trans_eq (by ring)
  have harea : K * b^2 ≤ n^2 := by
    have hhi : (b:ℝ) * Real.sqrt K ≤ n :=
      (le_div_iff₀ hs).1 (Nat.floor_le (by positivity))
    have ht := pow_le_pow_left₀ (by positivity) hhi 2
    rw [mul_pow, Real.sq_sqrt hk.le, mul_comm] at ht
    exact_mod_cast ht
  have hfit : n + b ≤ (n / b + 2) * b := by
    rw [add_mul]
    have : n < n / b * b + b := Nat.lt_div_mul_add hb
    omega
  exact ⟨b, n / b + 2,
    ⟨hb, by positivity, hfit, by omega, cell_count h.K_large hb hlow, harea⟩,
    length_bound h hlow⟩

end Cutoff
