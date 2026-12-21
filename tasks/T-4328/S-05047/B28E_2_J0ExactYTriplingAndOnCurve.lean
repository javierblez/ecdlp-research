import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B28E_2

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := 3 * P.1 ^ 2 / (2 * P.2)
  let x2 := lam ^ 2 - 2 * P.1
  (x2, lam * (P.1 - x2) - P.2)

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

def xTri {F : Type*} [Field F] (b x : F) : F :=
  (x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) / (3 * x * (x ^ 3 + 4 * b)) ^ 2

def yTri {F : Type*} [Field F] (b x y : F) : F :=
  y * (x ^ 12 + 220 * b * x ^ 9 - 1776 * b ^ 2 * x ^ 6 - 320 * b ^ 3 * x ^ 3 - 512 * b ^ 4) /
    (3 * x * (x ^ 3 + 4 * b)) ^ 3

/-- Exact `j = 0` Rational `y`-Coordinate Tripling Formula `y([3]P)`, CM `φ`-Invariance, Oddness,
    and Exact On-Curve Preservation `y([3]P)^2 = x([3]P)^3 + b` Theorem over ANY `Field F`. -/
theorem j0_exact_y_tripling_and_on_curve {F : Type*} [Field F] (b β x y : F)
    (hon : y ^ 2 = x ^ 3 + b) (hβ : β ^ 3 = 1)
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) (hpsi3 : 3 * x * (x ^ 3 + 4 * b) ≠ 0) :
    ((j0Add (j0Dbl (x, y)) (x, y)).2 = yTri b x y) ∧
    (yTri b (β * x) y = yTri b x y ∧ yTri b x (-y) = -yTri b x y) ∧
    (yTri b x y ^ 2 = xTri b x ^ 3 + b) := by
  have hb : b = y ^ 2 - x ^ 3 := by
    calc b = (x ^ 3 + b) - x ^ 3 := by ring
      _ = y ^ 2 - x ^ 3 := by rw [← hon]
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by ring
    rw [this]; exact mul_ne_zero h2 h4
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · unfold j0Add j0Dbl yTri; dsimp only
    have hx2 : (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x = (9 * x ^ 4 - 8 * x * y ^ 2) / (4 * y ^ 2) := by
      field_simp [h2, h4, hy]; ring
    have hdx : x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) = 3 * x * (x ^ 3 + 4 * b) / (4 * y ^ 2) := by
      rw [hx2, hb]; field_simp [h4, hy]; ring
    have hdy : y - (3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y) =
        (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (8 * y ^ 3) := by
      rw [hdx, hb]; field_simp [h2, h4, h8, hy]; ring
    have hlam2 :
        (y - (3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y)) /
          (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) =
        (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (2 * y * (3 * x * (x ^ 3 + 4 * b))) := by
      rw [hdy, hdx]; field_simp [h2, h4, h8, hy, hpsi3]; ring
    rw [hlam2, hx2]
    set d := 3 * x * (x ^ 3 + 4 * b)
    have hdne : d ≠ 0 := hpsi3
    field_simp [h2, h4, hy, hdne]
    dsimp only [d]; rw [hb]; ring
  · unfold yTri
    have h3 : (β * x) ^ 3 = x ^ 3 := by calc (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hβ]
      _ = x ^ 3 := one_mul _
    have h6 : (β * x) ^ 6 = x ^ 6 := by calc (β * x) ^ 6 = ((β * x) ^ 3) ^ 2 := by ring
      _ = (x ^ 3) ^ 2 := by rw [h3]
      _ = x ^ 6 := by ring
    have h9 : (β * x) ^ 9 = x ^ 9 := by calc (β * x) ^ 9 = ((β * x) ^ 3) ^ 3 := by ring
      _ = (x ^ 3) ^ 3 := by rw [h3]
      _ = x ^ 9 := by ring
    have h12 : (β * x) ^ 12 = x ^ 12 := by calc (β * x) ^ 12 = ((β * x) ^ 3) ^ 4 := by ring
      _ = (x ^ 3) ^ 4 := by rw [h3]
      _ = x ^ 12 := by ring
    have hden : (3 * (β * x) * ((β * x) ^ 3 + 4 * b)) ^ 3 = (3 * x * (x ^ 3 + 4 * b)) ^ 3 := by
      rw [h3]; calc (3 * (β * x) * (x ^ 3 + 4 * b)) ^ 3 = β ^ 3 * (3 * x * (x ^ 3 + 4 * b)) ^ 3 := by ring
        _ = 1 * (3 * x * (x ^ 3 + 4 * b)) ^ 3 := by rw [hβ]
        _ = (3 * x * (x ^ 3 + 4 * b)) ^ 3 := one_mul _
    rw [hden, h12, h9, h6, h3]
  · unfold yTri; ring
  · unfold yTri xTri
    set d := 3 * x * (x ^ 3 + 4 * b)
    have hdne : d ≠ 0 := hpsi3
    field_simp [hdne]
    dsimp only [d]; rw [hon]; ring

end B28E_2
