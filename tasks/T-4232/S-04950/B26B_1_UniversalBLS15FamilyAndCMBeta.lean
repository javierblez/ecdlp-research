import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B26B_1

def rBLS15 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 8 - u ^ 7 + u ^ 5 - u ^ 4 + u ^ 3 - u + 1

def pBLS15_3 {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) ^ 2 * (u ^ 10 + u ^ 5 + 1) + 3 * u

def yBLS15_3 {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) * (2 * u ^ 5 + 1)

def betaBLS15 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 11 - 3 * u ^ 10 + 4 * u ^ 9 - 4 * u ^ 8 + 4 * u ^ 7 - 3 * u ^ 6 +
  2 * u ^ 4 - 2 * u ^ 3 + 2 * u ^ 2 - u + 1

def qBetaBLS15 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 10 - 4 * u ^ 9 + 8 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 - 19 * u ^ 5 +
  18 * u ^ 4 - 14 * u ^ 3 + 10 * u ^ 2 - 6 * u + 3

/-- Universal `BLS15` (`k = 15, j = 0, D = 3`) Family & Pure-Integer Degree-11 CM Cube Root Theorem
    over ANY `CommRing R`. -/
theorem universal_bls15_family_and_cm_beta {R : Type*} [CommRing R] (u : R) :
    let r := rBLS15 u
    let p3 := pBLS15_3 u
    let t := u + 1
    let y3 := yBLS15_3 u
    let β := betaBLS15 u
    (u ^ 10 + u ^ 5 + 1 = (u ^ 2 + u + 1) * r) ∧
    (u ^ 15 - 1 = (u ^ 5 - 1) * (u ^ 2 + u + 1) * r) ∧
    (4 * p3 = 3 * t ^ 2 + y3 ^ 2) ∧
    (p3 + 3 - 3 * t = (u - 1) ^ 2 * (u ^ 2 + u + 1) * r) ∧
    (β ^ 2 + β + 1 = qBetaBLS15 u * p3) ∧
    ((u ^ 5) ^ 2 + u ^ 5 + 1 = (u ^ 2 + u + 1) * r) := by
  dsimp only [rBLS15, pBLS15_3, yBLS15_3, betaBLS15, qBetaBLS15]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end B26B_1
