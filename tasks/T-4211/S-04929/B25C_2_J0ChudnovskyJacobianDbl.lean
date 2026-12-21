import Mathlib.Tactic.Ring

namespace B25C_2

/-- Chudnovsky-Jacobian 5-tuple `(X, Y, Z, Z2, Z3)` on `j = 0` curve `Y^2 = X^3 + b * Z3^2`
    with cached powers `Z2 = Z^2, Z3 = Z^3`. -/
def chudJ0Dbl {R : Type*} [CommRing R] (X Y Z Z2 Z3 : R) : R × R × R × R × R :=
  let M := 3 * X ^ 2
  let Y2 := Y ^ 2
  let S := 4 * X * Y2
  let X' := M ^ 2 - 2 * S
  let Y' := M * (S - X') - 8 * Y2 ^ 2
  let Z' := 2 * Y * Z
  let Z2' := 4 * Y2 * Z2
  let Z3' := 8 * Y * Y2 * Z3
  (X', Y', Z', Z2', Z3')

/-- `j = 0` Chudnovsky-Jacobian Doubling Cached-Power Invariant Preservation, Exact Curve Closure,
    and CM `φ`-Equivariance Theorem over ANY `CommRing R`. -/
theorem j0_chudnovsky_dbl_laws {R : Type*} [CommRing R] (b β X Y Z Z2 Z3 : R)
    (hZ2 : Z2 = Z ^ 2) (hZ3 : Z3 = Z ^ 3) (hβ : β ^ 3 = 1) :
    let P' := chudJ0Dbl X Y Z Z2 Z3
    (P'.2.2.2.1 = P'.2.2.1 ^ 2 ∧ P'.2.2.2.2 = P'.2.2.1 ^ 3) ∧
    (P'.2.1 ^ 2 - (P'.1 ^ 3 + b * P'.2.2.2.2 ^ 2) = 64 * Y ^ 6 * (Y ^ 2 - (X ^ 3 + b * Z3 ^ 2))) ∧
    (chudJ0Dbl (β * X) Y Z Z2 Z3 = (β * P'.1, P'.2.1, P'.2.2.1, P'.2.2.2.1, P'.2.2.2.2)) := by
  dsimp only
  refine ⟨⟨by unfold chudJ0Dbl; dsimp only; rw [hZ2]; ring,
           by unfold chudJ0Dbl; dsimp only; rw [hZ3]; ring⟩,
          by unfold chudJ0Dbl; dsimp only; ring, ?_⟩
  unfold chudJ0Dbl; dsimp only
  apply Prod.ext
  · calc (3 * (β * X) ^ 2) ^ 2 - 2 * (4 * (β * X) * Y ^ 2)
        = β ^ 3 * (9 * β * X ^ 4) - 8 * β * X * Y ^ 2 := by ring
      _ = 1 * (9 * β * X ^ 4) - 8 * β * X * Y ^ 2 := by rw [hβ]
      _ = β * ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) := by ring
  apply Prod.ext
  · calc 3 * (β * X) ^ 2 * (4 * (β * X) * Y ^ 2 - ((3 * (β * X) ^ 2) ^ 2 - 2 * (4 * (β * X) * Y ^ 2))) -
          8 * (Y ^ 2) ^ 2
        = β ^ 3 * (36 * X ^ 3 * Y ^ 2) - (β ^ 3) ^ 2 * (27 * X ^ 6) - 8 * Y ^ 4 := by ring
      _ = 1 * (36 * X ^ 3 * Y ^ 2) - 1 ^ 2 * (27 * X ^ 6) - 8 * Y ^ 4 := by rw [hβ]
      _ = 3 * X ^ 2 * (4 * X * Y ^ 2 - ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2))) - 8 * (Y ^ 2) ^ 2 := by ring
  apply Prod.ext; · rfl
  apply Prod.ext <;> rfl

end B25C_2
