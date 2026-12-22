import Mathlib.Tactic

/-!
BLS24 cyclotomic divisibility.
The subgroup order is r(z) = z^8 - z^4 + 1.
The field characteristic satisfies 3 p(z) = (z - 1)^2 r(z) + 3 z.
When 6561 is a unit, r(z) divides Phi_24(p(z)) = p^8 - p^4 + 1.
-/

/-- BLS24 subgroup-order polynomial `r(z)`. -/
def bls24R {R : Type*} [CommRing R] (z : R) : R :=
  z ^ 8 - z ^ 4 + 1

/-- Cleared BLS24 characteristic numerator `3 p(z)`. -/
def bls24S {R : Type*} [CommRing R] (z : R) : R :=
  (z - 1) ^ 2 * bls24R z + 3 * z

/-- Integer cofactor of the cleared cyclotomic value. -/
def bls24Q {R : Type*} [CommRing R] (z : R) : R :=
  6481 - 316 * z - 774 * z ^ 2 - 1184 * z ^ 3 + 5524 * z ^ 4 - 824 * z ^ 5 -
    596 * z ^ 6 - 1364 * z ^ 7 - 1633 * z ^ 8 + 436 * z ^ 9 + 792 * z ^ 10 +
    2876 * z ^ 11 - 6019 * z ^ 12 - 356 * z ^ 13 + 4602 * z ^ 14 - 604 * z ^ 15 +
    420 * z ^ 16 + 20 * z ^ 17 - 4684 * z ^ 18 + 7604 * z ^ 19 - 7905 * z ^ 20 +
    9068 * z ^ 21 - 2904 * z ^ 22 - 11588 * z ^ 23 + 16946 * z ^ 24 - 9856 * z ^ 25 +
    2100 * z ^ 26 + 1000 * z ^ 27 + 2321 * z ^ 28 - 11912 * z ^ 29 + 16456 * z ^ 30 -
    5984 * z ^ 31 - 13751 * z ^ 32 + 35368 * z ^ 33 - 53844 * z ^ 34 + 54560 * z ^ 35 -
    22684 * z ^ 36 - 38368 * z ^ 37 + 105084 * z ^ 38 - 140648 * z ^ 39 +
    110200 * z ^ 40 - 8456 * z ^ 41 - 127100 * z ^ 42 + 232528 * z ^ 43 -
    245674 * z ^ 44 + 137056 * z ^ 45 + 62748 * z ^ 46 - 263560 * z ^ 47 +
    357371 * z ^ 48 - 281264 * z ^ 49 + 63336 * z ^ 50 + 183824 * z ^ 51 -
    328635 * z ^ 52 + 302960 * z ^ 53 - 140476 * z ^ 54 - 54208 * z ^ 55 +
    177690 * z ^ 56 - 187672 * z ^ 57 + 113016 * z ^ 58 - 17672 * z ^ 59 -
    46123 * z ^ 60 + 62216 * z ^ 61 - 45024 * z ^ 62 + 18712 * z ^ 63 +
    158 * z ^ 64 - 7520 * z ^ 65 + 7168 * z ^ 66 - 4256 * z ^ 67 + 1813 * z ^ 68 -
    560 * z ^ 69 + 120 * z ^ 70 - 16 * z ^ 71 + z ^ 72

/-- If `3 p = s(z)` and `6561` is a unit, then `r(z)` divides `Phi_24(p)`. -/
theorem j0_bls24_phi24_div {R : Type*} [CommRing R] (z p u : R)
    (hp : 3 * p = bls24S z) (hu : 6561 * u = 1) :
    p ^ 8 - p ^ 4 + 1 = bls24R z * (u * bls24Q z) := by
  have hclear :
      (bls24S z) ^ 8 - 81 * (bls24S z) ^ 4 + 6561 = bls24R z * bls24Q z := by
    simp only [bls24S, bls24R, bls24Q]
    ring
  have hscale :
      6561 * (p ^ 8 - p ^ 4 + 1) =
        (bls24S z) ^ 8 - 81 * (bls24S z) ^ 4 + 6561 := by
    rw [← hp]
    ring
  calc
    p ^ 8 - p ^ 4 + 1 = u * (6561 * (p ^ 8 - p ^ 4 + 1)) := by
      rw [← mul_assoc, mul_comm u 6561, hu, one_mul]
    _ = u * (bls24R z * bls24Q z) := by
      rw [hscale, hclear]
    _ = bls24R z * (u * bls24Q z) := by
      ring
