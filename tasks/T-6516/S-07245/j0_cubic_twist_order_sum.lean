import Mathlib.Tactic

/-!
The three cubic-twist order formulae on a j = 0 curve sum to 6 (p + 1).
-/

/-- The three displayed cubic-twist order terms sum to `6 * (p + 1)`. -/
theorem j0_cubic_twist_order_sum {R : Type*} [CommRing R] (p t v : R) :
    (2 * (p + 1) - 2 * t) +
        (2 * (p + 1) - (-t + 3 * v)) +
        (2 * (p + 1) - (-t - 3 * v)) =
      6 * (p + 1) := by
  ring
