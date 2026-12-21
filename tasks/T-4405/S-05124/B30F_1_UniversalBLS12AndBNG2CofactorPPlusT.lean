import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B30F_1

/-- Universal `BLS12` Compact `G_2` Cofactor `3*h_2(u) = (u - 1)^2*(p + t) + 3` &
    Universal `BN` Compact `G_2` Cofactor `h_2(u) = p + t - 1 = p + 6*u^2` Theorem over ANY `CommRing R`. -/
theorem universal_bls12_and_bn_g2_cofactor_p_plus_t {R : Type*} [CommRing R] (u : R) :
    let r12 := u ^ 4 - u ^ 2 + 1
    let p12 := (u - 1) ^ 2 * r12 + 3 * u
    let t12 := u + 1
    let y12 := (u - 1) * (2 * u ^ 2 - 1)
    let pBN := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
    let rBN := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
    let tBN := 6 * u ^ 2 + 1
    let yBN := 6 * u ^ 2 + 4 * u + 1
    (2 * (p12 ^ 2 + 9) - 3 * ((3 * t12 ^ 2 - 2 * p12) - 3 * (t12 * y12)) =
      2 * r12 * ((u - 1) ^ 2 * (p12 + 3 * t12) + 9)) ∧
    (pBN - rBN = 6 * u ^ 2 ∧ pBN - rBN = tBN - 1) ∧
    (2 * (pBN ^ 2 + 1) - (tBN ^ 2 - 2 * pBN + 3 * tBN * yBN) = 2 * rBN * (pBN + tBN - 1)) := by
  dsimp only
  refine ⟨by ring, ⟨by ring, by ring⟩, by ring⟩

end B30F_1
