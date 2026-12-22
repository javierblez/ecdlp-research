import Mathlib

namespace ECDLP.R962

/-- Cyclotomic factorization for the degree-3 torus order:
`r^3 - 1 = (r - 1) * (r^2 + r + 1)`. -/
theorem phi3_mul (r : ℤ) :
    r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) := by
  ring

/-- The Bezout identity `(r + 2) * (r - 1) - (r^2 + r + 1) = -3`. -/
theorem bezout_phi3 (r : ℤ) :
    (r + 2) * (r - 1) - (r ^ 2 + r + 1) = -3 := by
  ring

/-- Any common divisor of `r - 1` and `r^2 + r + 1` divides `3`. -/
theorem common_divisor_dvd_three (r d : ℤ)
    (h1 : d ∣ r - 1) (h2 : d ∣ r ^ 2 + r + 1) : d ∣ 3 := by
  have hmul : d ∣ (r + 2) * (r - 1) := dvd_mul_of_dvd_right h1 (r + 2)
  have hsub : d ∣ (r + 2) * (r - 1) - (r ^ 2 + r + 1) := dvd_sub hmul h2
  have heq : (r + 2) * (r - 1) - (r ^ 2 + r + 1) = -3 := bezout_phi3 r
  rw [heq] at hsub
  exact dvd_neg.mp hsub

/-- The integer gcd of `r - 1` and `r^2 + r + 1` divides `3`. -/
theorem gcd_dvd_three (r : ℤ) :
    (Int.gcd (r - 1) (r ^ 2 + r + 1) : ℤ) ∣ 3 := by
  have h1 : (Int.gcd (r - 1) (r ^ 2 + r + 1) : ℤ) ∣ r - 1 :=
    Int.gcd_dvd_left _ _
  have h2 : (Int.gcd (r - 1) (r ^ 2 + r + 1) : ℤ) ∣ r ^ 2 + r + 1 :=
    Int.gcd_dvd_right _ _
  exact common_divisor_dvd_three r _ h1 h2

/-- Field rational-inverse identity for the degree-3 norm-one torus
parameterization. If `alpha * (n + beta_r) = n + beta` and `alpha != 1`,
then `n * (alpha - 1) = beta - alpha * beta_r`. -/
theorem rational_inverse {K : Type*} [Field K]
    (alpha n beta beta_r : K)
    (h : alpha * (n + beta_r) = n + beta) (_hne : alpha ≠ 1) :
    n * (alpha - 1) = beta - alpha * beta_r := by
  have hexp : n * (alpha - 1) =
      alpha * (n + beta_r) - (n + beta) + (beta - alpha * beta_r) := by
    ring
  rw [hexp, h]
  ring

end ECDLP.R962
