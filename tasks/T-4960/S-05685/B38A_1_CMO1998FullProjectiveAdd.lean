import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B38A_1

def cmoAdd {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let Y1Z2 := Y1 * Z2
  let X1Z2 := X1 * Z2
  let Z1Z2 := Z1 * Z2
  let u := Y2 * Z1 - Y1Z2
  let uu := u ^ 2
  let v := X2 * Z1 - X1Z2
  let vv := v ^ 2
  let vvv := v * vv
  let R0 := vv * X1Z2
  let A := uu * Z1Z2 - vvv - 2 * R0
  (v * A, u * (R0 - A) - vvv * Y1Z2, vvv * Z1Z2)

def affineAdd {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F × F :=
  let s := (y2 - y1) / (x2 - x1)
  let x3 := s ^ 2 - x1 - x2
  (x3, s * (x1 - x3) - y1)

/-- Cohen-Miyaji-Ono (ASIACRYPT 1998) Full Homogeneous Projective Addition `add-1998-cmo`:
    Exact `CommRing` Syzygy Curve Closure, Projective Commutativity & Exact Affine Equivalence. -/
theorem cmo1998_full_proj_add_closure_and_comm {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    let (X3, Y3, Z3) := cmoAdd X1 Y1 Z1 X2 Y2 Z2
    (Y1 ^ 2 * Z1 = X1 ^ 3 + a * X1 * Z1 ^ 2 + b * Z1 ^ 3 →
     Y2 ^ 2 * Z2 = X2 ^ 3 + a * X2 * Z2 ^ 2 + b * Z2 ^ 3 →
     Y3 ^ 2 * Z3 = X3 ^ 3 + a * X3 * Z3 ^ 2 + b * Z3 ^ 3) ∧
    cmoAdd X2 Y2 Z2 X1 Y1 Z1 = (-X3, -Y3, -Z3) := by
  dsimp only
  constructor
  · intro hon1 hon2
    unfold cmoAdd; dsimp only
    set E1 := Y1 ^ 2 * Z1 - (X1 ^ 3 + a * X1 * Z1 ^ 2 + b * Z1 ^ 3)
    set E2 := Y2 ^ 2 * Z2 - (X2 ^ 3 + a * X2 * Z2 ^ 2 + b * Z2 ^ 3)
    have hE1 : E1 = 0 := sub_eq_zero.mpr hon1
    have hE2 : E2 = 0 := sub_eq_zero.mpr hon2
    set u := Y2 * Z1 - Y1 * Z2
    set v := X2 * Z1 - X1 * Z2
    set A := u ^ 2 * (Z1 * Z2) - v * v ^ 2 - 2 * (v ^ 2 * (X1 * Z2))
    apply sub_eq_zero.mp
    calc (u * (v ^ 2 * (X1 * Z2) - A) - v * v ^ 2 * (Y1 * Z2)) ^ 2 * (v * v ^ 2 * (Z1 * Z2)) -
         ((v * A) ^ 3 + a * (v * A) * (v * v ^ 2 * (Z1 * Z2)) ^ 2 + b * (v * v ^ 2 * (Z1 * Z2)) ^ 3)
        = v ^ 6 * Z2 ^ 3 * (v ^ 2 * X2 * Z1 - A) * E1 +
          v ^ 6 * Z1 ^ 3 * (A - v ^ 2 * X1 * Z2) * E2 := by
            dsimp only [E1, E2, A, u, v]; ring
      _ = 0 := by rw [hE1, hE2]; ring
  · unfold cmoAdd; dsimp only
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring

theorem cmo1998_full_proj_add_affine_equiv {F : Type*} [Field F]
    (X1 Y1 Z1 X2 Y2 Z2 : F) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hne : X1 / Z1 ≠ X2 / Z2) :
    let (X3, Y3, Z3) := cmoAdd X1 Y1 Z1 X2 Y2 Z2
    Z3 ≠ 0 ∧ (X3 / Z3, Y3 / Z3) = affineAdd (X1 / Z1) (Y1 / Z1) (X2 / Z2) (Y2 / Z2) := by
  unfold cmoAdd affineAdd; dsimp only
  set v := X2 * Z1 - X1 * Z2
  have hv : v ≠ 0 := by
    intro h0; apply hne
    field_simp [hZ1, hZ2]
    calc X1 * Z2 = X2 * Z1 - v := by dsimp only [v]; ring
      _ = X2 * Z1 := by rw [h0, sub_zero]
      _ = Z1 * X2 := mul_comm _ _
  have hdx : X2 / Z2 - X1 / Z1 = v / (Z1 * Z2) := by
    dsimp only [v]; field_simp [hZ1, hZ2]
  have hZ3 : v * v ^ 2 * (Z1 * Z2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hv (pow_ne_zero 2 hv)) (mul_ne_zero hZ1 hZ2)
  refine ⟨hZ3, ?_⟩
  rw [hdx]
  apply Prod.ext
  · field_simp [hZ1, hZ2, hv]; dsimp only [v]; ring
  · field_simp [hZ1, hZ2, hv]; dsimp only [v]; ring

end B38A_1
