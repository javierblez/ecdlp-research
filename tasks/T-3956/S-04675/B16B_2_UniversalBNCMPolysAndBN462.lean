import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace B16B_2

def pBN {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

def rBN {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

def betaBN {R : Type*} [CommRing R] (u : R) : R :=
  18 * u ^ 3 + 18 * u ^ 2 + 9 * u + 1

def lamBN {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Universal Barreto-Naehrig (`j = 0`) closed-form CM cube-root polynomials over ANY `CommRing R`:
    1. `β_BN(u) = 18*u^3 + 18*u^2 + 9*u + 1` is an exact root of `Φ_3(X) = X^2 + X + 1` mod `p_BN(u)`,
    2. `λ_BN(u) = 36*u^3 + 18*u^2 + 6*u + 1` is an exact root of `Φ_3(X) = X^2 + X + 1` mod `r_BN(u)`,
    3. Exact BN Cornacchia CM factorization `4*p_BN(u) = (6*u^2 + 1)^2 + 3*(6*u^2 + 4*u + 1)^2`. -/
theorem universal_bn_cm_cube_roots {R : Type*} [CommRing R] (u : R) :
    (betaBN u ^ 2 + betaBN u + 1 = (9 * u ^ 2 + 9 * u + 3) * pBN u) ∧
    (lamBN u ^ 2 + lamBN u + 1 = (36 * u ^ 2 + 3) * rBN u) ∧
    (4 * pBN u = (6 * u ^ 2 + 1) ^ 2 + 3 * (6 * u ^ 2 + 4 * u + 1) ^ 2) := by
  unfold betaBN lamBN pBN rBN
  exact ⟨by ring, by ring, by ring⟩

def u462 : ℤ := 2 ^ 114 + 2 ^ 101 - 2 ^ 14 - 1

/-- Concrete 462-bit `BN462` (`y^2 = x^3 + 5`, `G = (-1, 2)`) certificate instantiating the
    universal BN polynomial identities. -/
theorem bn462_concrete_cert :
    pBN u462 % 12 = 7 ∧
    ((2 : ℤ) ^ 2 - ((-1 : ℤ) ^ 3 + 5)) % pBN u462 = 0 ∧
    (betaBN u462 ^ 2 + betaBN u462 + 1) % pBN u462 = 0 ∧
    (lamBN u462 ^ 2 + lamBN u462 + 1) % rBN u462 = 0 := by
  have huniv := universal_bn_cm_cube_roots u462
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pBN u462; norm_num
  · norm_num
  · rw [huniv.1]; exact Int.mul_emod_left _ _
  · rw [huniv.2.1]; exact Int.mul_emod_left _ _

end B16B_2
