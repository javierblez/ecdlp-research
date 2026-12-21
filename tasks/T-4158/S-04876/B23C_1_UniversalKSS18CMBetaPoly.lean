import Mathlib.Tactic.Ring

namespace B23C_1

def P18 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 8 + 5 * u ^ 7 + 7 * u ^ 6 + 37 * u ^ 5 + 188 * u ^ 4 + 259 * u ^ 3 + 343 * u ^ 2 +
  1763 * u + 2401

/-- Universal closed-form degree-7 scaled base-field CM cube root `24 * β_KSS18(u)` for EVERY `KSS18` curve. -/
def betaKSS18_24 {R : Type*} [CommRing R] (u : R) : R :=
  -(u ^ 7 + 3 * u ^ 6 + 4 * u ^ 5 + 44 * u ^ 4 + 118 * u ^ 3 + 71 * u ^ 2 + 483 * u + 1142)

def qKSS18 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 6 + u ^ 5 + 5 * u ^ 4 + 43 * u ^ 3 + 41 * u ^ 2 + 64 * u + 532

/-- Universal `KSS18` (`k = 18, j = 0`) Closed-Form Base-Field CM Cube-Root Polynomial Theorem
    over ANY `CommRing R`:
    `B24(u)^2 + 24*B24(u) + 24^2 = Q18(u) * (21 * p_KSS18(u))` identically (hence `B24(u) / 24`
    and its conjugate `-1 - B24(u) / 24` are exact primitive cube roots of unity mod `p_KSS18(u)`!). -/
theorem universal_kss18_cm_beta_poly {R : Type*} [CommRing R] (u : R) :
    (betaKSS18_24 u ^ 2 + 24 * betaKSS18_24 u + 576 = qKSS18 u * P18 u) ∧
    ((-24 - betaKSS18_24 u) ^ 2 + 24 * (-24 - betaKSS18_24 u) + 576 = qKSS18 u * P18 u) := by
  unfold betaKSS18_24 qKSS18 P18
  exact ⟨by ring, by ring⟩

end B23C_1
