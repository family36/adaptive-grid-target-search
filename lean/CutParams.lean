import R0067.Spec

/-! Parameters common to the deterministic covering and the stopped process. -/

open R0067
namespace Cutoff

noncomputable section

structure Params (n K : ℕ) (δ : ℝ) : Prop where
  n_pos : 0 < n
  n_even : Even n
  n_large : 2 ^ 128 ≤ n ^ 2
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 2
  K_large : 2 ^ 56 ≤ K
  K_le : (K : ℝ) ≤ ((2 : ℝ) ^ 49 * n) ^ (1 / (1 + δ))

def limit (n K : ℕ) (δ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-52 : ℤ) * n * (K : ℝ) ^ (1 + δ)

def bound (K : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - 15 * (K : ℝ) / 16)

end
end Cutoff
