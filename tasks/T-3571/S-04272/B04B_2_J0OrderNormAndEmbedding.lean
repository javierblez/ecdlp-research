import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B04B_2

/-- Universal `j = 0` Cornacchia group-order norm factorization:
    from `4*p = t^2 + 3*y^2`, both `#E = p + 1 - t` and quadratic twist `#E' = p + 1 + t`
    satisfy exact `D = 3` norm identities `4*#E = (t - 2)^2 + 3*y^2` and `4*#E' = (t + 2)^2 + 3*y^2`. -/
theorem j0_cornacchia_order_norm (p t y : ℤ) (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    4 * (p + 1 - t) = (t - 2) ^ 2 + 3 * y ^ 2 ∧
    4 * (p + 1 + t) = (t + 2) ^ 2 + 3 * y ^ 2 := by
  constructor <;> linarith

/-- Exact `k = 6` cyclotomic embedding-degree trace criterion: whenever `r ∣ (p + 1 - t)`,
    `r ∣ (p^2 - p + 1)` if and only if `r ∣ (t^2 - 3*t + 3)`. -/
theorem embedding_deg_6_iff_trace (r p t : ℤ) (hord : r ∣ p + 1 - t) :
    r ∣ p ^ 2 - p + 1 ↔ r ∣ t ^ 2 - 3 * t + 3 := by
  rcases hord with ⟨h, hh⟩
  have hp : p = r * h + (t - 1) := by linarith
  have hdiff : (p ^ 2 - p + 1) - (t ^ 2 - 3 * t + 3) = r * (h * (r * h + 2 * t - 3)) := by
    rw [hp]; ring
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q - h * (r * h + 2 * t - 3), ?_⟩
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨q + h * (r * h + 2 * t - 3), ?_⟩
    linarith

/-- Exact `k = 12` cyclotomic embedding-degree trace criterion: whenever `r ∣ (p + 1 - t)`,
    `r ∣ (p^4 - p^2 + 1)` if and only if `r ∣ ((t - 1)^4 - (t - 1)^2 + 1)`. -/
theorem embedding_deg_12_iff_trace (r p t : ℤ) (hord : r ∣ p + 1 - t) :
    r ∣ p ^ 4 - p ^ 2 + 1 ↔ r ∣ (t - 1) ^ 4 - (t - 1) ^ 2 + 1 := by
  rcases hord with ⟨h, hh⟩
  have hp : p = r * h + (t - 1) := by linarith
  set s := t - 1
  have hdiff : (p ^ 4 - p ^ 2 + 1) - (s ^ 4 - s ^ 2 + 1) =
      r * (h * (r ^ 3 * h ^ 3 + 4 * r ^ 2 * h ^ 2 * s + 6 * r * h * s ^ 2 +
                4 * s ^ 3 - r * h - 2 * s)) := by
    rw [hp]; ring
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q - h * (r ^ 3 * h ^ 3 + 4 * r ^ 2 * h ^ 2 * s + 6 * r * h * s ^ 2 +
                4 * s ^ 3 - r * h - 2 * s), ?_⟩
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨q + h * (r ^ 3 * h ^ 3 + 4 * r ^ 2 * h ^ 2 * s + 6 * r * h * s ^ 2 +
                4 * s ^ 3 - r * h - 2 * s), ?_⟩
    linarith

end B04B_2
