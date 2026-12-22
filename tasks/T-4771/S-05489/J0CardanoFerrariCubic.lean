import Mathlib.Tactic

/-!
# Cardano, Ferrari, Tschirnhaus, and Bring-Jerrard Equations

Formalizes Cardano's depressed cubic root formula, Tschirnhaus depression,
the universal cubic discriminant Vandermonde factorization, Ferrari's quartic
factorization via the resolvent cubic, and the `j = 0` 3-division polynomial link.
-/

/-- Universal Cardano depressed cubic formula over any commutative ring. -/
theorem cardano_depressed_cubic {R : Type} [CommRing R] (u v p q : R)
    (hsum : u ^ 3 + v ^ 3 = -q) (hprod : 3 * u * v = -p) :
    (u + v) ^ 3 + p * (u + v) + q = 0 := by
  linear_combination hsum + (u + v) * hprod

/-- Universal Tschirnhaus depression eliminating the quadratic term (cleared by 27a^2). -/
theorem tschirnhaus_depression {R : Type} [CommRing R] (a b c d t : R) :
    27 * a ^ 2 * (a * t ^ 3 + b * t ^ 2 + c * t + d) =
      (3 * a * t + b) ^ 3 +
      (9 * a * c - 3 * b ^ 2) * (3 * a * t + b) +
      (27 * a ^ 2 * d - 9 * a * b * c + 2 * b ^ 3) := by
  ring

/-- Universal cubic discriminant `-4p^3 - 27q^2` matches the Vandermonde square product. -/
theorem depressed_cubic_discriminant_vandermonde {R : Type} [CommRing R] (r1 r2 r3 : R)
    (hsum : r1 + r2 + r3 = 0) :
    let p := r1 * r2 + r1 * r3 + r2 * r3;
    let q := -(r1 * r2 * r3);
    -4 * p ^ 3 - 27 * q ^ 2 = (r1 - r2) ^ 2 * (r1 - r3) ^ 2 * (r2 - r3) ^ 2 := by
  have hr3 : r3 = -(r1 + r2) := by linear_combination hsum
  intro p q
  dsimp only [p, q]
  rw [hr3]
  ring

/-- Universal Ferrari quartic factorization governed by the resolvent cubic. -/
theorem ferrari_quartic_resolvent {R : Type} [CommRing R] (p q r s t u v : R)
    (huv_sum : u + v = p + s ^ 2)
    (huv_diff : s * (v - u) = q)
    (huv_prod : u * v = r) :
    (t ^ 2 + s * t + u) * (t ^ 2 - s * t + v) = t ^ 4 + p * t ^ 2 + q * t + r ∧
    s ^ 6 + 2 * p * s ^ 4 + (p ^ 2 - 4 * r) * s ^ 2 - q ^ 2 = 0 := by
  have hp : p = u + v - s ^ 2 := by linear_combination -huv_sum
  constructor
  · rw [hp, ← huv_diff, ← huv_prod]; ring
  · rw [hp, ← huv_diff, ← huv_prod]; ring

/-- Link to `j = 0`: pure cubic `x^3 + b` has discriminant `-27b^2` and 3-division splits cleanly. -/
theorem j0_pure_cubic_and_3div_ferrari {R : Type} [CommRing R] (x b : R) :
    (-4 * (0 : R) ^ 3 - 27 * b ^ 2 = -27 * b ^ 2) ∧
    (3 * x ^ 4 + 12 * b * x = 3 * x * (x ^ 3 + 4 * b)) := by
  constructor <;> ring
