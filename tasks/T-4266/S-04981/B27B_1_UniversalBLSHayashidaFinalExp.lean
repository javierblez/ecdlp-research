import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B27B_1

/-- Universal Hayashida-Hayasaka-Teruya (2020) Factorized Hard-Part Final Exponentiation Theorem
    for BOTH `BLS12` (`k = 12, j = 0`) AND `BLS24` (`k = 24, j = 0`) over ANY `CommRing R`. -/
theorem universal_bls12_and_bls24_hayashida_final_exp {R : Type*} [CommRing R] (u : R) :
    let r12 := u ^ 4 - u ^ 2 + 1
    let p12 := (u - 1) ^ 2 * r12 + 3 * u
    let r24 := u ^ 8 - u ^ 4 + 1
    let p24 := (u - 1) ^ 2 * r24 + 3 * u
    (r12 * ((u - 1) ^ 2 * (3 * u + p12) * (9 * u ^ 2 + p12 ^ 2 - 9) + 81) =
      p12 ^ 4 - 9 * p12 ^ 2 + 81) ∧
    (r24 * ((u - 1) ^ 2 * (3 * u + p24) * (9 * u ^ 2 + p24 ^ 2) * (81 * u ^ 4 + p24 ^ 4 - 81) + 6561) =
      p24 ^ 8 - 81 * p24 ^ 4 + 6561) := by
  dsimp only
  constructor
  · set r12 := u ^ 4 - u ^ 2 + 1
    set p12 := (u - 1) ^ 2 * r12 + 3 * u
    have hp : (u - 1) ^ 2 * r12 = p12 - 3 * u := by dsimp only [p12]; ring
    calc r12 * ((u - 1) ^ 2 * (3 * u + p12) * (9 * u ^ 2 + p12 ^ 2 - 9) + 81)
        = ((u - 1) ^ 2 * r12) * (3 * u + p12) * (9 * u ^ 2 + p12 ^ 2 - 9) + 81 * r12 := by ring
      _ = (p12 - 3 * u) * (3 * u + p12) * (9 * u ^ 2 + p12 ^ 2 - 9) + 81 * (u ^ 4 - u ^ 2 + 1) := by rw [hp]
      _ = p12 ^ 4 - 9 * p12 ^ 2 + 81 := by ring
  · set r24 := u ^ 8 - u ^ 4 + 1
    set p24 := (u - 1) ^ 2 * r24 + 3 * u
    have hp : (u - 1) ^ 2 * r24 = p24 - 3 * u := by dsimp only [p24]; ring
    calc r24 * ((u - 1) ^ 2 * (3 * u + p24) * (9 * u ^ 2 + p24 ^ 2) * (81 * u ^ 4 + p24 ^ 4 - 81) + 6561)
        = ((u - 1) ^ 2 * r24) * (3 * u + p24) * (9 * u ^ 2 + p24 ^ 2) * (81 * u ^ 4 + p24 ^ 4 - 81) +
          6561 * r24 := by ring
      _ = (p24 - 3 * u) * (3 * u + p24) * (9 * u ^ 2 + p24 ^ 2) * (81 * u ^ 4 + p24 ^ 4 - 81) +
          6561 * (u ^ 8 - u ^ 4 + 1) := by rw [hp]
      _ = p24 ^ 8 - 81 * p24 ^ 4 + 6561 := by ring

end B27B_1
