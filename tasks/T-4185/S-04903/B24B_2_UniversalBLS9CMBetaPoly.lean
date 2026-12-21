import Mathlib.Tactic.Ring

namespace B24B_2

def rBLS9 {R : Type*} [CommRing R] (u : R) : R := u ^ 6 + u ^ 3 + 1
def pBLS9_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * rBLS9 u + 3 * u

/-- Universal pure-integer degree-7 base-field CM cube root for EVERY `BLS9` (`k = 9, j = 0`) curve. -/
def betaBLS9 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 7 - 3 * u ^ 6 + 4 * u ^ 5 - 3 * u ^ 4 + 2 * u ^ 2 - u + 1

def qBLS9 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 6 - 4 * u ^ 5 + 8 * u ^ 4 - 11 * u ^ 3 + 10 * u ^ 2 - 6 * u + 3

/-- Universal `BLS9` Closed-Form Pure-Integer CM Cube-Root Polynomial Theorem over ANY `CommRing R`:
    `β_BLS9(u)^2 + β_BLS9(u) + 1 = Q_9(u) * (3 * p_BLS9(u))` identically (zero denominator!). -/
theorem universal_bls9_cm_beta_poly {R : Type*} [CommRing R] (u : R) :
    (betaBLS9 u ^ 2 + betaBLS9 u + 1 = qBLS9 u * pBLS9_3 u) ∧
    ((-1 - betaBLS9 u) ^ 2 + (-1 - betaBLS9 u) + 1 = qBLS9 u * pBLS9_3 u) := by
  unfold betaBLS9 qBLS9 pBLS9_3 rBLS9
  exact ⟨by ring, by ring⟩

end B24B_2
