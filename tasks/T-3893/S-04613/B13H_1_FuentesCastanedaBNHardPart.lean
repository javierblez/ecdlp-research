import Mathlib.Tactic.Ring

namespace B13H_1

/-- Devegili-Scott-Dahab (2007) exact `BN` final-exponentiation hard-part quotient and
    Fuentes-Castañeda et al. (SAC 2011) optimal shared-exponent vector `(λ0, λ1, λ2, λ3)`
    over ANY `CommRing R` (computing BN254 final exponentiation with only 3 `u`-powers!). -/
theorem bn_hard_part_dsd_and_fuentes {R : Type*} [CommRing R] (u : R) :
    let p := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
    let r := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
    let h := p ^ 3 + (6 * u ^ 2 + 1) * p ^ 2 +
      (-36 * u ^ 3 - 18 * u ^ 2 - 12 * u + 1) * p +
      (-36 * u ^ 3 - 30 * u ^ 2 - 18 * u - 2)
    let A := 12 * u ^ 3 + 6 * u ^ 2 + 4 * u
    let l0 := A + 6 * u ^ 2 + 2 * u + 1
    let l1 := A
    let l2 := A + 2 * u
    let l3 := A - 1
    (p ^ 4 - p ^ 2 + 1 = r * h) ∧
    (2 * u * (6 * u ^ 2 + 3 * u + 1) * (p ^ 4 - p ^ 2 + 1) =
      r * (l0 + l1 * p + l2 * p ^ 2 + l3 * p ^ 3)) := by
  dsimp only
  set p : R := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
  set r : R := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
  have hpr : p = r + 6 * u ^ 2 := by dsimp only [p, r]; ring
  have hdsd : p ^ 4 - p ^ 2 + 1 = r * (p ^ 3 + (6 * u ^ 2 + 1) * p ^ 2 +
      (-36 * u ^ 3 - 18 * u ^ 2 - 12 * u + 1) * p +
      (-36 * u ^ 3 - 30 * u ^ 2 - 18 * u - 2)) := by
    have hstep : p ^ 4 - p ^ 2 + 1 - r * (p ^ 3 + (6 * u ^ 2 + 1) * p ^ 2 +
        (-36 * u ^ 3 - 18 * u ^ 2 - 12 * u + 1) * p +
        (-36 * u ^ 3 - 30 * u ^ 2 - 18 * u - 2)) =
        (p - r - 6 * u ^ 2) * (p ^ 3 + (6 * u ^ 2 + 1) * p ^ 2) +
        (36 * u ^ 4 - r + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1) *
          (p ^ 2 + (6 * u ^ 2) * p + 1) + 0 := by
      dsimp only [p, r]; ring
    dsimp only [p, r]; ring
  refine ⟨hdsd, ?_⟩
  rw [hdsd]
  have hfc : 2 * u * (6 * u ^ 2 + 3 * u + 1) *
      (p ^ 3 + (6 * u ^ 2 + 1) * p ^ 2 +
        (-36 * u ^ 3 - 18 * u ^ 2 - 12 * u + 1) * p +
        (-36 * u ^ 3 - 30 * u ^ 2 - 18 * u - 2)) =
      ((12 * u ^ 3 + 6 * u ^ 2 + 4 * u + 6 * u ^ 2 + 2 * u + 1) +
        (12 * u ^ 3 + 6 * u ^ 2 + 4 * u) * p +
        (12 * u ^ 3 + 6 * u ^ 2 + 4 * u + 2 * u) * p ^ 2 +
        (12 * u ^ 3 + 6 * u ^ 2 + 4 * u - 1) * p ^ 3) := by
    dsimp only [p]; ring
  rw [← mul_assoc, mul_comm (2 * u * (6 * u ^ 2 + 3 * u + 1)) r, mul_assoc, hfc]

end B13H_1
