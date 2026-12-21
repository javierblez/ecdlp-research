import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B26B_2

def rBLS27 {R : Type*} [CommRing R] (u : R) : R := u ^ 18 + u ^ 9 + 1

def pBLS27_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * rBLS27 u + 3 * u

def yBLS27_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) * (2 * u ^ 9 + 1)

def betaBLS27 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 19 - 3 * u ^ 18 + 4 * u ^ 17 - 4 * u ^ 16 + 4 * u ^ 15 - 4 * u ^ 14 +
  4 * u ^ 13 - 4 * u ^ 12 + 4 * u ^ 11 - 3 * u ^ 10 +
  2 * u ^ 8 - 2 * u ^ 7 + 2 * u ^ 6 - 2 * u ^ 5 + 2 * u ^ 4 - 2 * u ^ 3 + 2 * u ^ 2 - u + 1

def qBetaBLS27 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 18 - 4 * u ^ 17 + 8 * u ^ 16 - 12 * u ^ 15 + 16 * u ^ 14 - 20 * u ^ 13 +
  24 * u ^ 12 - 28 * u ^ 11 + 32 * u ^ 10 - 35 * u ^ 9 +
  34 * u ^ 8 - 30 * u ^ 7 + 26 * u ^ 6 - 22 * u ^ 5 + 18 * u ^ 4 - 14 * u ^ 3 + 10 * u ^ 2 - 6 * u + 3

/-- Universal `BLS27` (`k = 27, j = 0, D = 3`) Family & Pure-Integer Degree-19 CM Cube Root Theorem
    over ANY `CommRing R`. -/
theorem universal_bls27_family_and_cm_beta {R : Type*} [CommRing R] (u : R) :
    let r := rBLS27 u
    let p3 := pBLS27_3 u
    let t := u + 1
    let y3 := yBLS27_3 u
    let β := betaBLS27 u
    (4 * p3 = 3 * t ^ 2 + y3 ^ 2) ∧
    (p3 + 3 - 3 * t = (u - 1) ^ 2 * r) ∧
    (u ^ 27 - 1 = (u ^ 9 - 1) * r) ∧
    (β ^ 2 + β + 1 = qBetaBLS27 u * p3) ∧
    ((u ^ 9) ^ 2 + u ^ 9 + 1 = r) := by
  dsimp only [rBLS27, pBLS27_3, yBLS27_3, betaBLS27, qBetaBLS27]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

end B26B_2
