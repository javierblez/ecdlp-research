import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B40A_1

def jacAdd {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let Z1Z1 := Z1 ^ 2
  let Z2Z2 := Z2 ^ 2
  let U1 := X1 * Z2Z2
  let U2 := X2 * Z1Z1
  let S1 := Y1 * Z2 * Z2Z2
  let S2 := Y2 * Z1 * Z1Z1
  let H := U2 - U1
  let I := (2 * H) ^ 2
  let J := H * I
  let r := 2 * (S2 - S1)
  let V := U1 * I
  let X3 := r ^ 2 - J - 2 * V
  let Y3 := r * (V - X3) - 2 * S1 * J
  let Z3 := ((Z1 + Z2) ^ 2 - Z1Z1 - Z2Z2) * H
  (X3, Y3, Z3)

def affineAdd {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F × F :=
  let s := (y2 - y1) / (x2 - x1)
  let x3 := s ^ 2 - x1 - x2
  (x3, s * (x1 - x3) - y1)

/-- General `(a, b)` Full Jacobian Short-Weierstrass Addition `add-2007-bl` Exact `CommRing`
    Syzygy Curve Closure & Jacobian Commutativity Theorem. -/
theorem general_full_jacobian_add_closure_and_comm {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    let (X3, Y3, Z3) := jacAdd X1 Y1 Z1 X2 Y2 Z2
    (Y1 ^ 2 = X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6 →
     Y2 ^ 2 = X2 ^ 3 + a * X2 * Z2 ^ 4 + b * Z2 ^ 6 →
     Y3 ^ 2 = X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6) ∧
    jacAdd X2 Y2 Z2 X1 Y1 Z1 = (X3, -Y3, -Z3) := by
  dsimp only
  constructor
  · intro hon1 hon2
    unfold jacAdd; dsimp only
    set E1 := Y1 ^ 2 - (X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6)
    set E2 := Y2 ^ 2 - (X2 ^ 3 + a * X2 * Z2 ^ 4 + b * Z2 ^ 6)
    have hE1 : E1 = 0 := sub_eq_zero.mpr hon1
    have hE2 : E2 = 0 := sub_eq_zero.mpr hon2
    set U1 := X1 * Z2 ^ 2
    set U2 := X2 * Z1 ^ 2
    set H := U2 - U1
    set r := 2 * (Y2 * Z1 * Z1 ^ 2 - Y1 * Z2 * Z2 ^ 2)
    set X3 := r ^ 2 - H * (2 * H) ^ 2 - 2 * (U1 * (2 * H) ^ 2)
    apply sub_eq_zero.mp
    calc (r * (U1 * (2 * H) ^ 2 - X3) - 2 * (Y1 * Z2 * Z2 ^ 2) * (H * (2 * H) ^ 2)) ^ 2 -
         (X3 ^ 3 + a * X3 * (((Z1 + Z2) ^ 2 - Z1 ^ 2 - Z2 ^ 2) * H) ^ 4 +
          b * (((Z1 + Z2) ^ 2 - Z1 ^ 2 - Z2 ^ 2) * H) ^ 6)
        = 16 * H ^ 3 * Z2 ^ 6 * (4 * H ^ 2 * U2 - X3) * E1 +
          16 * H ^ 3 * Z1 ^ 6 * (X3 - 4 * H ^ 2 * U1) * E2 := by
            dsimp only [E1, E2, X3, r, H, U1, U2]; ring
      _ = 0 := by rw [hE1, hE2]; ring
  · unfold jacAdd; dsimp only
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring

theorem general_full_jacobian_add_affine_equiv {F : Type*} [Field F]
    (X1 Y1 Z1 X2 Y2 Z2 : F) (h2 : (2 : F) ≠ 0) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hne : X1 / Z1 ^ 2 ≠ X2 / Z2 ^ 2) :
    let (X3, Y3, Z3) := jacAdd X1 Y1 Z1 X2 Y2 Z2
    Z3 ≠ 0 ∧ (X3 / Z3 ^ 2, Y3 / Z3 ^ 3) = affineAdd (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) (X2 / Z2 ^ 2) (Y2 / Z2 ^ 3) := by
  unfold jacAdd affineAdd; dsimp only
  set H := X2 * Z1 ^ 2 - X1 * Z2 ^ 2
  have hH : H ≠ 0 := by
    intro h0; apply hne
    field_simp [hZ1, hZ2]
    calc X1 * Z2 ^ 2 = X2 * Z1 ^ 2 - H := by dsimp only [H]; ring
      _ = X2 * Z1 ^ 2 := by rw [h0, sub_zero]
      _ = Z1 ^ 2 * X2 := mul_comm _ _
  have hZ3_eq : ((Z1 + Z2) ^ 2 - Z1 ^ 2 - Z2 ^ 2) * H = 2 * Z1 * Z2 * H := by ring
  have hZ3 : 2 * Z1 * Z2 * H ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hZ1) hZ2) hH
  have hdx : X2 / Z2 ^ 2 - X1 / Z1 ^ 2 = H / (Z1 ^ 2 * Z2 ^ 2) := by
    dsimp only [H]; field_simp [hZ1, hZ2]
  rw [hZ3_eq, hdx]
  refine ⟨hZ3, ?_⟩
  apply Prod.ext
  · field_simp [h2, hZ1, hZ2, hH]; dsimp only [H]; ring
  · field_simp [h2, hZ1, hZ2, hH]; dsimp only [H]; ring

end B40A_1
