import Mathlib.Tactic.Ring

namespace B11F_1

/-- `BLS48` (`k = 48`, `j = 0`, `D = 3`, 256-bit security) scaled family polynomials over any `CommRing R`. -/
def bls48R {R : Type*} [CommRing R] (u : R) : R := u ^ 16 - u ^ 8 + 1
def bls48T {R : Type*} [CommRing R] (u : R) : R := u + 1
def bls48P3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * bls48R u + 3 * u
def bls48Y3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) * (2 * u ^ 8 - 1)

/-- Exact `BLS48` CM norm equation (`4*p = t^2 + 3*y^2` scaled by 9), exact subgroup order
    divisibility (`r ∣ (p + 1 - t)`), and `Φ_48(u) * (u^8 + 1) = u^24 + 1` over any `CommRing R`. -/
theorem bls48_cm_order_and_cyclotomic {R : Type*} [CommRing R] (u : R) :
    (12 * bls48P3 u = 9 * bls48T u ^ 2 + 3 * bls48Y3 u ^ 2) ∧
    (bls48P3 u + 3 - 3 * bls48T u = (u - 1) ^ 2 * bls48R u) ∧
    ((u ^ 8 + 1) * bls48R u = u ^ 24 + 1) := by
  unfold bls48P3 bls48T bls48Y3 bls48R
  refine ⟨by ring, by ring, by ring⟩

end B11F_1
