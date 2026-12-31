import CutParams

/-! A deterministic family for each shift, chosen before the path and targets. -/

open R0067
namespace Cutoff

open scoped Classical in
def Cover (n K : ℕ) (δ : ℝ) : Prop :=
  ∃ (b : ℕ) (family : Cell b → Finset (Fin K → Finset (Cell n))), 0 < b ∧
    (∀ s, ((family s).card : ℝ) ≤ (2:ℝ)^((K:ℝ)/16)) ∧
    (∀ s, ∀ D ∈ family s, ∀ j, 8 * (D j).card ≤ n^2) ∧
    ∀ (u : Cell n) (p : List (Cell n)) (xs : Fin K → Cell n),
      (u::p).Nodup → (u::p).IsChain Adj → (p.length : ℝ) < limit n K δ →
      (List.ofFn xs).Sublist p →
      b^2 ≤ 2 * (Finset.univ.filter fun s => ∃ D ∈ family s, ∀ j, xs j ∈ D j).card

end Cutoff
