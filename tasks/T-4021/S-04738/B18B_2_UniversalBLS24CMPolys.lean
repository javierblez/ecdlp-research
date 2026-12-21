import Mathlib.Tactic.Ring

namespace B18B_2

def threePBLS24 {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) + 3 * u

def rBLS24 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 8 - u ^ 4 + 1

def betaBLS24 {R : Type*} [CommRing R] (u : R) : R :=
  -(u ^ 9 - 3 * u ^ 8 + 4 * u ^ 7 - 4 * u ^ 6 + 3 * u ^ 5 - 2 * u ^ 3 + 2 * u ^ 2 - u + 2)

/-- Universal `BLS24` (`k = 24, j = 0`) closed-form CM cube-root polynomials and Cornacchia
    factorization over ANY `CommRing R`:
    1. `β_BLS24(u)` satisfies `β^2 + β + 1 = Q_24(u) * (3*p_BLS24(u))` identically!
    2. Both `-u^4` and `u^4 - 1` satisfy `X^2 + X + 1 = r_BLS24(u)` identically!
    3. Exact cleared-denominator Cornacchia CM norm `12*(3*p_BLS24) = 9*(u + 1)^2 + 3*((u - 1)*(2*u^4 - 1))^2`. -/
theorem universal_bls24_cm_polys {R : Type*} [CommRing R] (u : R) :
    (betaBLS24 u ^ 2 + betaBLS24 u + 1 =
      (u ^ 8 - 4 * u ^ 7 + 8 * u ^ 6 - 12 * u ^ 5 + 15 * u ^ 4 - 14 * u ^ 3 +
        10 * u ^ 2 - 6 * u + 3) * threePBLS24 u) ∧
    ((-u ^ 4) ^ 2 + (-u ^ 4) + 1 = rBLS24 u) ∧
    ((u ^ 4 - 1) ^ 2 + (u ^ 4 - 1) + 1 = rBLS24 u) ∧
    (12 * threePBLS24 u = 9 * (u + 1) ^ 2 + 3 * ((u - 1) * (2 * u ^ 4 - 1)) ^ 2) := by
  unfold betaBLS24 threePBLS24 rBLS24
  exact ⟨by ring, by ring, by ring, by ring⟩

end B18B_2
