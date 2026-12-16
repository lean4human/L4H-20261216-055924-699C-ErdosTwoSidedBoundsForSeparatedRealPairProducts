import Mathlib

open Filter

/-- At distinct unordered pairs of different elements, the products differ by at least one. -/
def RealPairProductsSeparated (n : ℕ) (A : Finset ℝ) : Prop :=
  (∀ x ∈ A, (1 : ℝ) ≤ x ∧ x ≤ (n : ℝ)) ∧
    ∀ ⦃a b c d : ℝ⦄,
      a ∈ A → b ∈ A → c ∈ A → d ∈ A → a < b → c < d →
        (a ≠ c ∨ b ≠ d) → 1 ≤ |a * b - c * d|

noncomputable def pairProductScale (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2)

/-- Erdős's two strict bounds on the largest admissible real set. -/
def wishpool_target_prop : Prop :=
  ∃ lower upper : ℝ, 0 < lower ∧ lower < upper ∧
    ∀ᶠ (n : ℕ) in atTop,
      (∃ A : Finset ℝ, RealPairProductsSeparated n A ∧
        (Nat.primeCounting n : ℝ) + lower * pairProductScale n < (A.card : ℝ)) ∧
      ∀ A : Finset ℝ, RealPairProductsSeparated n A →
        (A.card : ℝ) < (Nat.primeCounting n : ℝ) + upper * pairProductScale n
