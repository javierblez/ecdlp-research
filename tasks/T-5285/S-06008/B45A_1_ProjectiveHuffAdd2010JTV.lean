import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace B45A_1

def projHuffAdd {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let m1 := X1 * X2
  let m2 := Y1 * Y2
  let m3 := Z1 * Z2
  let u1 := X1 * Z2 + X2 * Z1
  let u2 := Y1 * Z2 + Y2 * Z1
  let p1 := m3 + m1
  let q1 := m3 - m1
  let p2 := m3 + m2
  let q2 := m3 - m2
  (u1 * p2 ^ 2 * q1, u2 * p1 ^ 2 * q2, p1 * q1 * p2 * q2)

/-- Joye-Tibouchi-Vergnaud (CT-RSA 2010) Projective Huff Unified Addition `add-2010-jtv`:
    Exact `c1^4*c2^4`-Homogeneity, Commutativity, Neutral `(0 : 0 : 1)` & Inverse `(-X : -Y : Z)`. -/
theorem projective_huff_add_2010jtv_algebra {R : Type*} [CommRing R]
    (X1 Y1 Z1 X2 Y2 Z2 c1 c2 : R) :
    let (X3, Y3, Z3) := projHuffAdd X1 Y1 Z1 X2 Y2 Z2
    projHuffAdd (c1 * X1) (c1 * Y1) (c1 * Z1) (c2 * X2) (c2 * Y2) (c2 * Z2) =
      (c1 ^ 4 * c2 ^ 4 * X3, c1 ^ 4 * c2 ^ 4 * Y3, c1 ^ 4 * c2 ^ 4 * Z3) ∧
    projHuffAdd X1 Y1 Z1 X2 Y2 Z2 = projHuffAdd X2 Y2 Z2 X1 Y1 Z1 ∧
    projHuffAdd 0 0 1 X2 Y2 Z2 = (X2 * Z2 ^ 3, Y2 * Z2 ^ 3, Z2 ^ 4) ∧
    (projHuffAdd (-X1) (-Y1) Z1 X1 Y1 Z1).1 = 0 ∧
    (projHuffAdd (-X1) (-Y1) Z1 X1 Y1 Z1).2.1 = 0 := by
  unfold projHuffAdd; dsimp only
  refine ⟨?_, ?_, ?_, by ring, by ring⟩
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring

private def huffCof {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  1 - x2 ^ 2 - y2 ^ 2 - 3 * x2 ^ 2 * y2 ^ 2
  - y1 * y2 + y1 * y2 ^ 3 - 3 * y1 * x2 ^ 2 * y2 - y1 * x2 ^ 2 * y2 ^ 3
  - x1 * x2 - 3 * x1 * x2 * y2 ^ 2 + x1 * x2 ^ 3 - x1 * x2 ^ 3 * y2 ^ 2
  - 3 * x1 * y1 * x2 * y2 - x1 * y1 * x2 * y2 ^ 3 - x1 * y1 * x2 ^ 3 * y2 + x1 * y1 * x2 ^ 3 * y2 ^ 3

private theorem affine_huff_closure {F : Type*} [Field F]
    (a b x1 y1 x2 y2 : F)
    (ha1 : a * x1 * (y1 ^ 2 - 1) - b * y1 * (x1 ^ 2 - 1) = 0)
    (ha2 : a * x2 * (y2 ^ 2 - 1) - b * y2 * (x2 ^ 2 - 1) = 0)
    (h1p1n : 1 + x1 * x2 ≠ 0) (h1q1n : 1 - x1 * x2 ≠ 0)
    (h1p2n : 1 + y1 * y2 ≠ 0) (h1q2n : 1 - y1 * y2 ≠ 0) :
    let x3 := (x1 + x2) * (1 + y1 * y2) / ((1 + x1 * x2) * (1 - y1 * y2))
    let y3 := (y1 + y2) * (1 + x1 * x2) / ((1 - x1 * x2) * (1 + y1 * y2))
    a * x3 * (y3 ^ 2 - 1) = b * y3 * (x3 ^ 2 - 1) := by
  dsimp only
  set Nx := (x1 + x2) * (1 + y1 * y2)
  set Dx := (1 + x1 * x2) * (1 - y1 * y2)
  set Ny := (y1 + y2) * (1 + x1 * x2)
  set Dy := (1 - x1 * x2) * (1 + y1 * y2)
  have hDx : Dx ≠ 0 := mul_ne_zero h1p1n h1q2n
  have hDy : Dy ≠ 0 := mul_ne_zero h1q1n h1p2n
  have hsyz : a * Nx * (Ny ^ 2 - Dy ^ 2) * Dx - b * Ny * (Nx ^ 2 - Dx ^ 2) * Dy =
      (1 + x1 * x2) * (1 + y1 * y2) *
        (huffCof x1 y1 x2 y2 * (a * x1 * (y1 ^ 2 - 1) - b * y1 * (x1 ^ 2 - 1)) +
         huffCof x2 y2 x1 y1 * (a * x2 * (y2 ^ 2 - 1) - b * y2 * (x2 ^ 2 - 1))) := by
    dsimp only [Nx, Dx, Ny, Dy]; unfold huffCof; ring
  have hgoal : a * Nx * (Ny ^ 2 - Dy ^ 2) * Dx = b * Ny * (Nx ^ 2 - Dx ^ 2) * Dy := by
    apply sub_eq_zero.mp; rw [hsyz, ha1, ha2]; ring
  field_simp [hDx, hDy]
  linear_combination hgoal

/-- Exact Affine Huff Equivalence & Projective Curve Closure of `add-2010-jtv` over ANY `Field F`. -/
theorem projective_huff_add_2010jtv_closure {F : Type*} [Field F]
    (a b X1 Y1 Z1 X2 Y2 Z2 : F)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hon1 : a * X1 * (Y1 ^ 2 - Z1 ^ 2) = b * Y1 * (X1 ^ 2 - Z1 ^ 2))
    (hon2 : a * X2 * (Y2 ^ 2 - Z2 ^ 2) = b * Y2 * (X2 ^ 2 - Z2 ^ 2))
    (hp1 : Z1 * Z2 + X1 * X2 ≠ 0) (hq1 : Z1 * Z2 - X1 * X2 ≠ 0)
    (hp2 : Z1 * Z2 + Y1 * Y2 ≠ 0) (hq2 : Z1 * Z2 - Y1 * Y2 ≠ 0) :
    let (X3, Y3, Z3) := projHuffAdd X1 Y1 Z1 X2 Y2 Z2
    let x1 := X1 / Z1; let y1 := Y1 / Z1
    let x2 := X2 / Z2; let y2 := Y2 / Z2
    (X3 / Z3 = (x1 + x2) * (1 + y1 * y2) / ((1 + x1 * x2) * (1 - y1 * y2))) ∧
    (Y3 / Z3 = (y1 + y2) * (1 + x1 * x2) / ((1 - x1 * x2) * (1 + y1 * y2))) ∧
    (a * X3 * (Y3 ^ 2 - Z3 ^ 2) = b * Y3 * (X3 ^ 2 - Z3 ^ 2)) := by
  unfold projHuffAdd; dsimp only
  set x1 := X1 / Z1
  set y1 := Y1 / Z1
  set x2 := X2 / Z2
  set y2 := Y2 / Z2
  set p1 := Z1 * Z2 + X1 * X2
  set q1 := Z1 * Z2 - X1 * X2
  set p2 := Z1 * Z2 + Y1 * Y2
  set q2 := Z1 * Z2 - Y1 * Y2
  have h1p1 : 1 + x1 * x2 = p1 / (Z1 * Z2) := by
    dsimp only [x1, x2, p1]; field_simp [hZ1, hZ2]
  have h1q1 : 1 - x1 * x2 = q1 / (Z1 * Z2) := by
    dsimp only [x1, x2, q1]; field_simp [hZ1, hZ2]
  have h1p2 : 1 + y1 * y2 = p2 / (Z1 * Z2) := by
    dsimp only [y1, y2, p2]; field_simp [hZ1, hZ2]
  have h1q2 : 1 - y1 * y2 = q2 / (Z1 * Z2) := by
    dsimp only [y1, y2, q2]; field_simp [hZ1, hZ2]
  have ha1 : a * x1 * (y1 ^ 2 - 1) - b * y1 * (x1 ^ 2 - 1) = 0 := by
    dsimp only [x1, y1]; field_simp [hZ1]
    calc a * X1 * (Y1 ^ 2 - Z1 ^ 2) - Y1 * b * (X1 ^ 2 - Z1 ^ 2)
        = a * X1 * (Y1 ^ 2 - Z1 ^ 2) - b * Y1 * (X1 ^ 2 - Z1 ^ 2) := by ring
      _ = 0 := sub_eq_zero.mpr hon1
      _ = Z1 ^ 3 * 0 := by ring
  have ha2 : a * x2 * (y2 ^ 2 - 1) - b * y2 * (x2 ^ 2 - 1) = 0 := by
    dsimp only [x2, y2]; field_simp [hZ2]
    calc a * X2 * (Y2 ^ 2 - Z2 ^ 2) - Y2 * b * (X2 ^ 2 - Z2 ^ 2)
        = a * X2 * (Y2 ^ 2 - Z2 ^ 2) - b * Y2 * (X2 ^ 2 - Z2 ^ 2) := by ring
      _ = 0 := sub_eq_zero.mpr hon2
      _ = Z2 ^ 3 * 0 := by ring
  have hxs : x1 + x2 = (X1 * Z2 + X2 * Z1) / (Z1 * Z2) := by dsimp only [x1, x2]; field_simp [hZ1, hZ2]
  have hys : y1 + y2 = (Y1 * Z2 + Y2 * Z1) / (Z1 * Z2) := by dsimp only [y1, y2]; field_simp [hZ1, hZ2]
  have haff_x : (X1 * Z2 + X2 * Z1) * p2 ^ 2 * q1 / (p1 * q1 * p2 * q2) =
      (x1 + x2) * (1 + y1 * y2) / ((1 + x1 * x2) * (1 - y1 * y2)) := by
    rw [hxs, h1p1, h1p2, h1q2]; field_simp [hZ1, hZ2, hp1, hq1, hp2, hq2]
  have haff_y : (Y1 * Z2 + Y2 * Z1) * p1 ^ 2 * q2 / (p1 * q1 * p2 * q2) =
      (y1 + y2) * (1 + x1 * x2) / ((1 - x1 * x2) * (1 + y1 * y2)) := by
    rw [hys, h1p1, h1q1, h1p2]; field_simp [hZ1, hZ2, hp1, hq1, hp2, hq2]
  refine ⟨haff_x, haff_y, ?_⟩
  have hZ3ne : p1 * q1 * p2 * q2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hp1 hq1) hp2) hq2
  have h1p1n : 1 + x1 * x2 ≠ 0 := by rw [h1p1]; exact div_ne_zero hp1 (mul_ne_zero hZ1 hZ2)
  have h1q1n : 1 - x1 * x2 ≠ 0 := by rw [h1q1]; exact div_ne_zero hq1 (mul_ne_zero hZ1 hZ2)
  have h1p2n : 1 + y1 * y2 ≠ 0 := by rw [h1p2]; exact div_ne_zero hp2 (mul_ne_zero hZ1 hZ2)
  have h1q2n : 1 - y1 * y2 ≠ 0 := by rw [h1q2]; exact div_ne_zero hq2 (mul_ne_zero hZ1 hZ2)
  have haff_on := affine_huff_closure a b x1 y1 x2 y2 ha1 ha2 h1p1n h1q1n h1p2n h1q2n
  dsimp only at haff_on
  rw [← haff_x, ← haff_y] at haff_on
  set Z3 := p1 * q1 * p2 * q2
  set X3 := (X1 * Z2 + X2 * Z1) * p2 ^ 2 * q1
  set Y3 := (Y1 * Z2 + Y2 * Z1) * p1 ^ 2 * q2
  have hmul := congrArg (fun v => v * Z3 ^ 3) haff_on
  have hL : a * (X3 / Z3) * ((Y3 / Z3) ^ 2 - 1) * Z3 ^ 3 = a * X3 * (Y3 ^ 2 - Z3 ^ 2) := by
    field_simp [hZ3ne]
  have hR : b * (Y3 / Z3) * ((X3 / Z3) ^ 2 - 1) * Z3 ^ 3 = b * Y3 * (X3 ^ 2 - Z3 ^ 2) := by
    field_simp [hZ3ne]
  rw [hL, hR] at hmul
  exact hmul

end B45A_1
