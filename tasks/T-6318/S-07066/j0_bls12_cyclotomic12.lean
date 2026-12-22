import Mathlib.Tactic

/-!
BLS12 cyclotomic divisibility.
The subgroup order is r(z) = z^4 - z^2 + 1.
The field characteristic satisfies 3 p(z) = (z - 1)^2 r(z) + 3 z.
When 81 is a unit, r(z) divides Phi_12(p(z)) = p^4 - p^2 + 1.
-/

/-- BLS12 subgroup-order polynomial `r(z)`. -/
def blsR {R : Type*} [CommRing R] (z : R) : R :=
  z ^ 4 - z ^ 2 + 1

/-- Cleared BLS12 characteristic numerator `3 p(z)`. -/
def blsS {R : Type*} [CommRing R] (z : R) : R :=
  (z - 1) ^ 2 * blsR z + 3 * z

/-- Integer cofactor of the cleared cyclotomic value. -/
def blsQ {R : Type*} [CommRing R] (z : R) : R :=
  73 - 14 * z + 70 * z ^ 2 - 38 * z ^ 3 - 14 * z ^ 4 + 28 * z ^ 5 - 90 * z ^ 6 +
    84 * z ^ 7 - 24 * z ^ 8 - 16 * z ^ 9 + 86 * z ^ 10 - 112 * z ^ 11 + 51 * z ^ 12 +
    36 * z ^ 13 - 93 * z ^ 14 + 76 * z ^ 15 - 8 * z ^ 16 - 32 * z ^ 17 + 25 * z ^ 18 -
    8 * z ^ 19 + z ^ 20

/-- If `3 p = s(z)` and `81` is a unit, then `r(z)` divides `Phi_12(p)`. -/
theorem j0_bls12_cyclotomic12 {R : Type*} [CommRing R] (z p u : R)
    (hp : 3 * p = blsS z) (hu : 81 * u = 1) :
    p ^ 4 - p ^ 2 + 1 = blsR z * (u * blsQ z) := by
  have hclear : (blsS z) ^ 4 - 9 * (blsS z) ^ 2 + 81 = blsR z * blsQ z := by
    simp only [blsS, blsR, blsQ]
    ring
  have hscale : 81 * (p ^ 4 - p ^ 2 + 1) = (blsS z) ^ 4 - 9 * (blsS z) ^ 2 + 81 := by
    rw [← hp]
    ring
  calc
    p ^ 4 - p ^ 2 + 1 = u * (81 * (p ^ 4 - p ^ 2 + 1)) := by
      rw [← mul_assoc, mul_comm u 81, hu, one_mul]
    _ = u * (blsR z * blsQ z) := by
      rw [hscale, hclear]
    _ = blsR z * (u * blsQ z) := by
      ring
