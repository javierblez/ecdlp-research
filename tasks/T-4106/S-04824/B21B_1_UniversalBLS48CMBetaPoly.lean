import Mathlib.Tactic.Ring

namespace B21B_1

def rBLS48 {R : Type*} [CommRing R] (u : R) : R := u ^ 16 - u ^ 8 + 1
def pBLS48_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * rBLS48 u + 3 * u

/-- Universal closed-form degree-17 base-field CM cube root of unity for EVERY `BLS48` curve. -/
def betaBLS48 {R : Type*} [CommRing R] (u : R) : R :=
  -(u ^ 17 - 3 * u ^ 16 + 4 * u ^ 15 - 4 * u ^ 14 + 4 * u ^ 13 - 4 * u ^ 12 + 4 * u ^ 11 -
    4 * u ^ 10 + 3 * u ^ 9 - 2 * u ^ 7 + 2 * u ^ 6 - 2 * u ^ 5 + 2 * u ^ 4 - 2 * u ^ 3 +
    2 * u ^ 2 - u + 2)

/-- Exact degree-16 cofactor `Φ_3(β_BLS48(u)) / (3 * p_BLS48(u))`. -/
def qBLS48 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 16 - 4 * u ^ 15 + 8 * u ^ 14 - 12 * u ^ 13 + 16 * u ^ 12 - 20 * u ^ 11 + 24 * u ^ 10 -
  28 * u ^ 9 + 31 * u ^ 8 - 30 * u ^ 7 + 26 * u ^ 6 - 22 * u ^ 5 + 18 * u ^ 4 - 14 * u ^ 3 +
  10 * u ^ 2 - 6 * u + 3

/-- Universal `BLS48` (`k = 48, j = 0`) Closed-Form CM Cube-Root Polynomial Theorem over ANY
    `CommRing R`:
    1. `β_BLS48(u)^2 + β_BLS48(u) + 1 = Q_48(u) * (3 * p_BLS48(u))` identically (hence `β_BLS48(u)`
       is a closed-form primitive cube root of unity mod `p` for EVERY `BLS48` curve!).
    2. Scalar GLV eigenvalues `λ = -u^8` and `λ' = u^8 - 1` satisfy `X^2 + X + 1 = r_BLS48(u)`. -/
theorem universal_bls48_cm_cube_root_polys {R : Type*} [CommRing R] (u : R) :
    (betaBLS48 u ^ 2 + betaBLS48 u + 1 = qBLS48 u * pBLS48_3 u) ∧
    ((-u ^ 8) ^ 2 + (-u ^ 8) + 1 = rBLS48 u) ∧
    ((u ^ 8 - 1) ^ 2 + (u ^ 8 - 1) + 1 = rBLS48 u) := by
  unfold betaBLS48 qBLS48 pBLS48_3 rBLS48
  exact ⟨by ring, by ring, by ring⟩

end B21B_1
