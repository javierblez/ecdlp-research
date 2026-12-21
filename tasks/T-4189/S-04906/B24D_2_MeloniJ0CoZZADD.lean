import Mathlib.Tactic.Ring

namespace B24D_2

def j0JacRes {R : Type*} [CommRing R] (b : R) (P : R × R × R) : R :=
  P.2.1 ^ 2 - (P.1 ^ 3 + b * P.2.2 ^ 6)

/-- Meloni (2007) Co-`Z` Jacobian addition `ZADD` returning `(P + Q, P')` sharing `Z3 = Z * (X2 - X1)`. -/
def cozZADD {R : Type*} [CommRing R] (X1 Y1 X2 Y2 Z : R) : (R × R × R) × (R × R × R) :=
  let d := X2 - X1
  let A := d ^ 2
  let B := X1 * A
  let C := X2 * A
  let D := (Y2 - Y1) ^ 2
  let E1 := Y1 * (C - B)
  let X3 := D - B - C
  let Y3 := (Y2 - Y1) * (B - X3) - E1
  let Z3 := Z * d
  ((X3, Y3, Z3), (B, E1, Z3))

/-- Meloni (2007) `j = 0` Co-`Z` Jacobian Addition `ZADD` Curve Closure & CM `φ`-Equivariance
    Theorem over ANY `CommRing R`:
    1. Updated `P'` satisfies `E(P') = d^6 * E(P)` identically.
    2. Sum `P + Q` satisfies `E(P + Q) = d^6 * E(P) + (B - X3) * d^3 * (E(P) - E(Q))` identically.
    3. Both outputs `(P + Q, P')` are `φ`-equivariant up to scaling `Z3 ↦ β * Z3` (`β^3 = 1`,
       preserving the exact affine CM image `(β*x, y)`!). -/
theorem meloni_j0_coz_zadd_laws {R : Type*} [CommRing R] (b β X1 Y1 X2 Y2 Z : R) (hβ : β ^ 3 = 1) :
    let out := cozZADD X1 Y1 X2 Y2 Z
    let d := X2 - X1
    let B := X1 * d ^ 2
    (j0JacRes b out.2 = d ^ 6 * j0JacRes b (X1, Y1, Z)) ∧
    (j0JacRes b out.1 = d ^ 6 * j0JacRes b (X1, Y1, Z) +
      (B - out.1.1) * d ^ 3 * (j0JacRes b (X1, Y1, Z) - j0JacRes b (X2, Y2, Z))) ∧
    (cozZADD (β * X1) Y1 (β * X2) Y2 Z =
      ((out.1.1 * β ^ 3 - (β - 1) * (Y2 - Y1) ^ 2 * 0 + (1 - β ^ 3) * (Y2 - Y1) ^ 2,
        out.1.2.1, β * out.1.2.2),
       (out.2.1, out.2.2.1, β * out.2.2.2))) := by
  dsimp only
  refine ⟨by unfold j0JacRes cozZADD; ring, by unfold j0JacRes cozZADD; ring, ?_⟩
  unfold cozZADD; dsimp only
  apply Prod.ext
  · apply Prod.ext
    · calc (Y2 - Y1) ^ 2 - β * X1 * (β * X2 - β * X1) ^ 2 - β * X2 * (β * X2 - β * X1) ^ 2
          = (Y2 - Y1) ^ 2 - β ^ 3 * (X1 * (X2 - X1) ^ 2 + X2 * (X2 - X1) ^ 2) := by ring
        _ = (Y2 - Y1) ^ 2 - 1 * (X1 * (X2 - X1) ^ 2 + X2 * (X2 - X1) ^ 2) := by rw [hβ]
        _ = ((Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2) * 1 -
            (β - 1) * (Y2 - Y1) ^ 2 * 0 + (1 - 1) * (Y2 - Y1) ^ 2 := by ring
        _ = ((Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2) * β ^ 3 -
            (β - 1) * (Y2 - Y1) ^ 2 * 0 + (1 - β ^ 3) * (Y2 - Y1) ^ 2 := by rw [hβ]
    apply Prod.ext
    · calc (Y2 - Y1) * (β * X1 * (β * X2 - β * X1) ^ 2 -
              ((Y2 - Y1) ^ 2 - β * X1 * (β * X2 - β * X1) ^ 2 - β * X2 * (β * X2 - β * X1) ^ 2)) -
            Y1 * (β * X2 * (β * X2 - β * X1) ^ 2 - β * X1 * (β * X2 - β * X1) ^ 2)
          = (Y2 - Y1) * (β ^ 3 * (2 * X1 + X2) * (X2 - X1) ^ 2 - (Y2 - Y1) ^ 2) -
            β ^ 3 * (Y1 * (X2 - X1) ^ 3) := by ring
        _ = (Y2 - Y1) * (1 * (2 * X1 + X2) * (X2 - X1) ^ 2 - (Y2 - Y1) ^ 2) -
            1 * (Y1 * (X2 - X1) ^ 3) := by rw [hβ]
        _ = (Y2 - Y1) * (X1 * (X2 - X1) ^ 2 -
              ((Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2)) -
            Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2) := by ring
    · ring
  · apply Prod.ext
    · calc β * X1 * (β * X2 - β * X1) ^ 2 = β ^ 3 * (X1 * (X2 - X1) ^ 2) := by ring
        _ = 1 * (X1 * (X2 - X1) ^ 2) := by rw [hβ]
        _ = X1 * (X2 - X1) ^ 2 := one_mul _
    apply Prod.ext
    · calc Y1 * (β * X2 * (β * X2 - β * X1) ^ 2 - β * X1 * (β * X2 - β * X1) ^ 2)
          = β ^ 3 * (Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2)) := by ring
        _ = 1 * (Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2)) := by rw [hβ]
        _ = Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2) := one_mul _
    · ring

end B24D_2
