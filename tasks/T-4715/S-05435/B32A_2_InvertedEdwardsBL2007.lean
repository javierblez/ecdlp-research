import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B32A_2

/-- Bernstein-Lange (2007) Inverted Twisted Edwards doubling (`dbl-2007-bl`, `3M + 4S + 1D`). -/
def invEdDbl {R : Type*} [CommRing R] (a d : R) (P : R × R × R) : R × R × R :=
  let (X, Y, Z) := P
  let A := X ^ 2
  let B := Y ^ 2
  let C := A + a * B
  let D := A - a * B
  let E := (X + Y) ^ 2 - A - B
  (C * D, E * (C - 2 * d * Z ^ 2), D * E)

/-- Bernstein-Lange (2007) Inverted Twisted Edwards addition (`add-2007-bl`, `9M + 1S + 1D`). -/
def invEdAdd {R : Type*} [CommRing R] (a d : R) (P Q : R × R × R) : R × R × R :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  let A := Z1 * Z2
  let B := d * A ^ 2
  let C := X1 * X2
  let D := Y1 * Y2
  let E := C * D
  let H := C - a * D
  let I := (X1 + Y1) * (X2 + Y2) - C - D
  ((E + B) * H, (E - B) * I, A * H * I)

/-- Bernstein-Lange (2007) Inverted Edwards Coordinates (`dbl-2007-bl` & `add-2007-bl`) Curve
    Preservation, Affine Equivalence, Commutativity & Homogeneity Theorem over ANY `Field F`. -/
theorem inverted_edwards_bl2007_dbl_and_add {F : Type*} [Field F]
    (a d l1 l2 X1 Y1 Z1 X2 Y2 Z2 : F)
    (h2 : (2 : F) ≠ 0) (hX1 : X1 ≠ 0) (hY1 : Y1 ≠ 0) (hX2 : X2 ≠ 0) (hY2 : Y2 ≠ 0)
    (hon1 : (a * Y1 ^ 2 + X1 ^ 2) * Z1 ^ 2 = X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4)
    (hC : X1 ^ 2 + a * Y1 ^ 2 ≠ 0) (hD : X1 ^ 2 - a * Y1 ^ 2 ≠ 0)
    (hF : X1 ^ 2 + a * Y1 ^ 2 - 2 * d * Z1 ^ 2 ≠ 0)
    (hH : X1 * X2 - a * (Y1 * Y2) ≠ 0) (hI : (X1 + Y1) * (X2 + Y2) - X1 * X2 - Y1 * Y2 ≠ 0)
    (hEBp : X1 * X2 * (Y1 * Y2) + d * (Z1 * Z2) ^ 2 ≠ 0)
    (hEBm : X1 * X2 * (Y1 * Y2) - d * (Z1 * Z2) ^ 2 ≠ 0) :
    let (Xd, Yd, Zd) := invEdDbl a d (X1, Y1, Z1)
    let (Xa, Ya, Za) := invEdAdd a d (X1, Y1, Z1) (X2, Y2, Z2)
    let x1 := Z1 / X1
    let y1 := Z1 / Y1
    let x2 := Z2 / X2
    let y2 := Z2 / Y2
    ((a * Yd ^ 2 + Xd ^ 2) * Zd ^ 2 = Xd ^ 2 * Yd ^ 2 + d * Zd ^ 4) ∧
    (Zd / Xd = 2 * x1 * y1 / (a * x1 ^ 2 + y1 ^ 2) ∧
     Zd / Yd = (y1 ^ 2 - a * x1 ^ 2) / (2 - a * x1 ^ 2 - y1 ^ 2)) ∧
    (invEdDbl a d (l1 * X1, l1 * Y1, l1 * Z1) = (l1 ^ 4 * Xd, l1 ^ 4 * Yd, l1 ^ 4 * Zd)) ∧
    (Za / Xa = (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2) ∧
     Za / Ya = (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2)) ∧
    (invEdAdd a d (X1, Y1, Z1) (X2, Y2, Z2) = invEdAdd a d (X2, Y2, Z2) (X1, Y1, Z1)) ∧
    (invEdAdd a d (l1 * X1, l1 * Y1, l1 * Z1) (l2 * X2, l2 * Y2, l2 * Z2) =
      ((l1 * l2) ^ 3 * Xa, (l1 * l2) ^ 3 * Ya, (l1 * l2) ^ 3 * Za)) := by
  dsimp only
  have hZ1 : Z1 ≠ 0 := by
    intro hz; rw [hz] at hon1
    have hxy0 : X1 ^ 2 * Y1 ^ 2 = 0 := by
      calc X1 ^ 2 * Y1 ^ 2 = X1 ^ 2 * Y1 ^ 2 + d * 0 ^ 4 := by ring
        _ = (a * Y1 ^ 2 + X1 ^ 2) * 0 ^ 2 := hon1.symm
        _ = 0 := by ring
    exact absurd hxy0 (mul_ne_zero (pow_ne_zero 2 hX1) (pow_ne_zero 2 hY1))
  have h2Z : 2 * X1 ^ 2 * Y1 ^ 2 - (X1 ^ 2 + a * Y1 ^ 2) * Z1 ^ 2 =
      Z1 ^ 2 * (X1 ^ 2 + a * Y1 ^ 2 - 2 * d * Z1 ^ 2) := by
    rw [← sub_eq_zero]
    calc 2 * X1 ^ 2 * Y1 ^ 2 - (X1 ^ 2 + a * Y1 ^ 2) * Z1 ^ 2 -
          Z1 ^ 2 * (X1 ^ 2 + a * Y1 ^ 2 - 2 * d * Z1 ^ 2)
        = 2 * (X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4 - (a * Y1 ^ 2 + X1 ^ 2) * Z1 ^ 2) := by ring
      _ = 2 * (X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4 - (X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4)) := by rw [hon1]
      _ = 0 := by ring
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold invEdDbl; dsimp only
    rw [← sub_eq_zero]
    have h0 : (a * Y1 ^ 2 + X1 ^ 2) * Z1 ^ 2 - (X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4) = 0 := by rw [hon1]; ring
    calc (a * (((X1 + Y1) ^ 2 - X1 ^ 2 - Y1 ^ 2) * (X1 ^ 2 + a * Y1 ^ 2 - 2 * d * Z1 ^ 2)) ^ 2 +
            ((X1 ^ 2 + a * Y1 ^ 2) * (X1 ^ 2 - a * Y1 ^ 2)) ^ 2) *
            ((X1 ^ 2 - a * Y1 ^ 2) * ((X1 + Y1) ^ 2 - X1 ^ 2 - Y1 ^ 2)) ^ 2 -
          (((X1 ^ 2 + a * Y1 ^ 2) * (X1 ^ 2 - a * Y1 ^ 2)) ^ 2 *
            (((X1 + Y1) ^ 2 - X1 ^ 2 - Y1 ^ 2) * (X1 ^ 2 + a * Y1 ^ 2 - 2 * d * Z1 ^ 2)) ^ 2 +
            d * ((X1 ^ 2 - a * Y1 ^ 2) * ((X1 + Y1) ^ 2 - X1 ^ 2 - Y1 ^ 2)) ^ 4)
        = 16 * d * X1 ^ 2 * Y1 ^ 2 * (X1 ^ 2 - a * Y1 ^ 2) ^ 4 *
            ((a * Y1 ^ 2 + X1 ^ 2) * Z1 ^ 2 - (X1 ^ 2 * Y1 ^ 2 + d * Z1 ^ 4)) := by ring
      _ = 16 * d * X1 ^ 2 * Y1 ^ 2 * (X1 ^ 2 - a * Y1 ^ 2) ^ 4 * 0 := by rw [h0]
      _ = 0 := by ring
  · unfold invEdDbl; dsimp only
    set C := X1 ^ 2 + a * Y1 ^ 2
    set D := X1 ^ 2 - a * Y1 ^ 2
    have hC' : C ≠ 0 := hC
    have hD' : D ≠ 0 := hD
    have hden : a * (Z1 / X1) ^ 2 + (Z1 / Y1) ^ 2 = Z1 ^ 2 * C / (X1 ^ 2 * Y1 ^ 2) := by
      dsimp only [C]; field_simp [hX1, hY1]; ring
    rw [hden]
    field_simp [hX1, hY1, hZ1, hC', hD']; ring
  · unfold invEdDbl; dsimp only
    set F_ := X1 ^ 2 + a * Y1 ^ 2 - 2 * d * Z1 ^ 2
    have hF' : F_ ≠ 0 := hF
    have hden : 2 - a * (Z1 / X1) ^ 2 - (Z1 / Y1) ^ 2 = Z1 ^ 2 * F_ / (X1 ^ 2 * Y1 ^ 2) := by
      field_simp [hX1, hY1]
      rw [← sub_eq_zero]
      calc (2 * X1 ^ 2 - a * Z1 ^ 2) * Y1 ^ 2 - Z1 ^ 2 * X1 ^ 2 - Z1 ^ 2 * F_
          = (2 * X1 ^ 2 * Y1 ^ 2 - (X1 ^ 2 + a * Y1 ^ 2) * Z1 ^ 2) -
            Z1 ^ 2 * (X1 ^ 2 + a * Y1 ^ 2 - 2 * d * Z1 ^ 2) := by dsimp only [F_]; ring
        _ = 0 := by rw [h2Z]; ring
    rw [hden]
    have h2XY : (X1 + Y1) ^ 2 - X1 ^ 2 - Y1 ^ 2 = 2 * X1 * Y1 := by ring
    rw [h2XY]
    field_simp [h2, hX1, hY1, hZ1, hF']
  · unfold invEdDbl; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold invEdAdd; dsimp only
    set H := X1 * X2 - a * (Y1 * Y2)
    set EBp := X1 * X2 * (Y1 * Y2) + d * (Z1 * Z2) ^ 2
    have hH' : H ≠ 0 := hH
    have hEBp' : EBp ≠ 0 := hEBp
    have hden : 1 + d * (Z1 / X1) * (Z2 / X2) * (Z1 / Y1) * (Z2 / Y2) =
        EBp / (X1 * X2 * Y1 * Y2) := by
      dsimp only [EBp]; field_simp [hX1, hY1, hX2, hY2]
    rw [hden]
    field_simp [hX1, hY1, hX2, hY2, hH', hEBp']; ring
  · unfold invEdAdd; dsimp only
    set I := (X1 + Y1) * (X2 + Y2) - X1 * X2 - Y1 * Y2
    set EBm := X1 * X2 * (Y1 * Y2) - d * (Z1 * Z2) ^ 2
    have hI' : I ≠ 0 := hI
    have hEBm' : EBm ≠ 0 := hEBm
    have hden : 1 - d * (Z1 / X1) * (Z2 / X2) * (Z1 / Y1) * (Z2 / Y2) =
        EBm / (X1 * X2 * Y1 * Y2) := by
      dsimp only [EBm]; field_simp [hX1, hY1, hX2, hY2]
    rw [hden]
    field_simp [hX1, hY1, hX2, hY2, hI', hEBm']
  · unfold invEdAdd; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold invEdAdd; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

end B32A_2
