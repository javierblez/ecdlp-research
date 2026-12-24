import Mathlib.Tactic

namespace ECDLP.R391J0

/--
Main theorem `ECDLP.R391J0.H1`: $j = 0$ $\mathbb{F}_{p^2}$ trace-discriminant doubling
over any `CommRing R`.
If `4 * p - t^2 = 3 * y^2`, then the quadratic extension Frobenius trace `t_2 = t^2 - 2 * p`
satisfies the exact $D = 3$ Cornacchia relation `4 * p^2 - (t^2 - 2 * p)^2 = 3 * (t * y)^2`
with CM norm component `y_2 = t * y`.
-/
theorem H1 {R : Type*} [CommRing R] (p t y : R)
    (hC : 4 * p - t ^ 2 = 3 * y ^ 2) :
    4 * p ^ 2 - (t ^ 2 - 2 * p) ^ 2 = 3 * (t * y) ^ 2 := by
  linear_combination t ^ 2 * hC

/--
General CM discriminant doubling over any `CommRing R`:
for arbitrary discriminant `D`, `4 * p - t^2 = D * y^2` implies
`4 * p^2 - (t^2 - 2 * p)^2 = D * (t * y)^2`.
-/
theorem cm_trace_discriminant_doubling {R : Type*} [CommRing R] (D p t y : R)
    (hC : 4 * p - t ^ 2 = D * y ^ 2) :
    4 * p ^ 2 - (t ^ 2 - 2 * p) ^ 2 = D * (t * y) ^ 2 := by
  linear_combination t ^ 2 * hC

/--
Exact $\mathbb{F}_{p^2}$ group-order factorization:
`#E(F_{p^2}) = p^2 + 1 - (t^2 - 2 * p) = (p + 1 - t) * (p + 1 + t) = #E(F_p) * #E^d(F_p)`.
-/
theorem fp2_group_order_factorization {R : Type*} [CommRing R] (p t : R) :
    p ^ 2 + 1 - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring

/--
Cleared $D = 3$ Cornacchia identities for the non-trivial sextic twists over $\mathbb{F}_{p^2}$
(such as the $\mathbb{G}_2$ twist curves of BN254 and BLS12-381):
with `t_2 = t^2 - 2 * p` and `y_2 = t * y`, both `t_2' = (t_2 ± 3 * y_2) / 2` with
`y_2' = (t_2 ∓ y_2) / 2` satisfy the exact cleared Cornacchia equation
`16 * p^2 - (t_2 ± 3 * y_2)^2 = 3 * (t_2 ∓ y_2)^2`.
-/
theorem fp2_sextic_twist_cornacchia {R : Type*} [CommRing R] (p t y : R)
    (hC : 4 * p - t ^ 2 = 3 * y ^ 2) :
    let t2 : R := t ^ 2 - 2 * p
    let y2 : R := t * y
    16 * p ^ 2 - (t2 + 3 * y2) ^ 2 = 3 * (t2 - y2) ^ 2 ∧
    16 * p ^ 2 - (t2 - 3 * y2) ^ 2 = 3 * (t2 + y2) ^ 2 := by
  have h2 : 4 * p ^ 2 - (t ^ 2 - 2 * p) ^ 2 = 3 * (t * y) ^ 2 := H1 p t y hC
  constructor
  · linear_combination 4 * h2
  · linear_combination 4 * h2

/--
Integer Hasse bound over $\mathbb{F}_{p^2}$:
from `4 * p - t^2 = 3 * y^2` in `ℤ`, it follows immediately that
`(t^2 - 2 * p)^2 ≤ 4 * p^2`.
-/
theorem fp2_hasse_bound_int (p t y : ℤ)
    (hC : 4 * p - t ^ 2 = 3 * y ^ 2) :
    (t ^ 2 - 2 * p) ^ 2 ≤ 4 * p ^ 2 := by
  have h2 : 4 * p ^ 2 - (t ^ 2 - 2 * p) ^ 2 = 3 * (t * y) ^ 2 := H1 p t y hC
  nlinarith [sq_nonneg (t * y)]

end ECDLP.R391J0
