import Mathlib.Data.Int.Basic
import Mathlib.Order.Monotone.Basic

/-- Equation (17) with u = v = 1 and c = 0, on zero-indexed sequences. -/
structure KimberlingMosesUnitSolution (k : Nat) (a b : Nat → Nat) : Prop where
  a_positive : ∀ n, 0 < a n
  b_positive : ∀ n, 0 < b n
  a_increasing : StrictMono a
  b_increasing : StrictMono b
  disjoint : ∀ i j, a i ≠ b j
  covers : ∀ x, 0 < x → (∃ i, a i = x) ∨ (∃ j, b j = x)
  first_b : b 0 = 1
  equation : ∀ n, a n = b n + b (n + k)

/-- The deviation uses integer subtraction. The maximum is attained at index zero. -/
def wishpool_target_prop : Prop :=
  ∀ (k : Nat), 1 ≤ k → ∀ (a b : Nat → Nat),
    KimberlingMosesUnitSolution k a b →
      a 0 = k + 2 ∧ ∀ n : Nat, (a n : Int) - 3 * (n : Int) ≤ (k : Int) + 2
