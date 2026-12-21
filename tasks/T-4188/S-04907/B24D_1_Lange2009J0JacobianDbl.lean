import Mathlib.Tactic.Ring

namespace B24D_1

def j0JacRes {R : Type*} [CommRing R] (b : R) (P : R × R × R) : R :=
  P.2.1 ^ 2 - (P.1 ^ 3 + b * P.2.2 ^ 6)

/-- Lange (2009) `dbl-2009-l` (`2M + 5S`) fastest `a = 0` Jacobian doubling (used in `libsecp256k1`,
    `blst`, `gnark`, `arkworks`). -/
def dbl2009l {R : Type*} [CommRing R] (P : R × R × R) : R × R × R :=
  let X := P.1; let Y := P.2.1; let Z := P.2.2
  let A := X ^ 2
  let B := Y ^ 2
  let C := B ^ 2
  let D := 2 * ((X + B) ^ 2 - A - C)
  let E := 3 * A
  let F := E ^ 2
  let X3 := F - 2 * D
  let Y3 := E * (D - X3) - 8 * C
  let Z3 := 2 * Y * Z
  (X3, Y3, Z3)

/-- Lange (2009) `2M + 5S` `a = 0` Jacobian Doubling Curve Closure, CM `φ`-Equivariance, and
    Coron Scaling Theorem over ANY `CommRing R`. -/
theorem lange2009_j0_dbl_laws {R : Type*} [CommRing R] (b β lam X Y Z : R) (hβ : β ^ 3 = 1) :
    let P := (X, Y, Z)
    let P3 := dbl2009l P
    (j0JacRes b P3 = 64 * Y ^ 6 * j0JacRes b P) ∧
    (dbl2009l (β * X, Y, Z) = (β * P3.1, P3.2.1, P3.2.2)) ∧
    (dbl2009l (lam ^ 2 * X, lam ^ 3 * Y, lam * Z) = (lam ^ 8 * P3.1, lam ^ 12 * P3.2.1, lam ^ 4 * P3.2.2)) := by
  dsimp only
  refine ⟨by unfold j0JacRes dbl2009l; ring, ?_, ?_⟩
  · unfold dbl2009l; dsimp only
    apply Prod.ext
    · calc (3 * (β * X) ^ 2) ^ 2 - 2 * (2 * ((β * X + Y ^ 2) ^ 2 - (β * X) ^ 2 - (Y ^ 2) ^ 2))
          = β ^ 3 * (9 * β * X ^ 4) - 8 * β * X * Y ^ 2 := by ring
        _ = 1 * (9 * β * X ^ 4) - 8 * β * X * Y ^ 2 := by rw [hβ]
        _ = β * ((3 * X ^ 2) ^ 2 - 2 * (2 * ((X + Y ^ 2) ^ 2 - X ^ 2 - (Y ^ 2) ^ 2))) := by ring
    apply Prod.ext
    · calc 3 * (β * X) ^ 2 *
            (2 * ((β * X + Y ^ 2) ^ 2 - (β * X) ^ 2 - (Y ^ 2) ^ 2) -
              ((3 * (β * X) ^ 2) ^ 2 - 2 * (2 * ((β * X + Y ^ 2) ^ 2 - (β * X) ^ 2 - (Y ^ 2) ^ 2)))) -
            8 * (Y ^ 2) ^ 2
          = β ^ 3 * (36 * X ^ 3 * Y ^ 2) - (β ^ 3) ^ 2 * (27 * X ^ 6) - 8 * Y ^ 4 := by ring
        _ = 1 * (36 * X ^ 3 * Y ^ 2) - 1 ^ 2 * (27 * X ^ 6) - 8 * Y ^ 4 := by rw [hβ]
        _ = 3 * X ^ 2 *
            (2 * ((X + Y ^ 2) ^ 2 - X ^ 2 - (Y ^ 2) ^ 2) -
              ((3 * X ^ 2) ^ 2 - 2 * (2 * ((X + Y ^ 2) ^ 2 - X ^ 2 - (Y ^ 2) ^ 2)))) -
            8 * (Y ^ 2) ^ 2 := by ring
    · ring
  · unfold dbl2009l; dsimp only
    apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B24D_1
