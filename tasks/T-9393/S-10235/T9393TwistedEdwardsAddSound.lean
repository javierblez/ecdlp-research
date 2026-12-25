import Mathlib.Tactic

/-!
# T-9393 (`ECDLP.R1070.H1`): Twisted Edwards Unified Addition Soundness

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R1070` closing Wave R1070 on `T-0001`:
1. Unconditional `[CommRing R]` cleared-denominator polynomial closure identity.
2. Exact reduction contract `ECDLP.R1070.H1` over any `[Field F]`.
3. Unified `d`-free doubling formula (`x3 = 2xy / (ax^2 + y^2)`, `y3 = (y^2 - ax^2) / (2 - ax^2 - y^2)`).
4. Identity, commutativity, inverse, negation homomorphism, order-2 translation `(0, -1)`,
   and division-free projective `(X : Y : Z)` addition closure over `[CommRing R]`.
-/

namespace ECDLP.R1070

/-- Unified twisted Edwards addition x-coordinate. -/
def edAddX {F : Type*} [Field F] (d x1 y1 x2 y2 : F) : F :=
  (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2)

/-- Unified twisted Edwards addition y-coordinate. -/
def edAddY {F : Type*} [Field F] (a d x1 y1 x2 y2 : F) : F :=
  (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2)

/-- Unconditional `[CommRing R]` cleared-denominator polynomial identity underlying
twisted Edwards unified addition soundness. -/
theorem edAdd_poly_closure {R : Type*} [CommRing R] {a d x1 y1 x2 y2 : R}
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 =
    (1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 := by
  have hmid :
      a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
        (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 -
        ((1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
          d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2) =
      (1 + (d * x1 * x2 * y1 * y2) ^ 2) * (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) -
        (1 - (d * x1 * x2 * y1 * y2) ^ 2) ^ 2 -
        d * x1 ^ 2 * y1 ^ 2 * (a * x2 ^ 2 + y2 ^ 2) ^ 2 -
        d * x2 ^ 2 * y2 ^ 2 * (a * x1 ^ 2 + y1 ^ 2) ^ 2 := by
    ring
  rw [h1, h2] at hmid
  linear_combination hmid

/-- Exact reduction contract `ECDLP.R1070.H1`: for any field `F` and points `(x1, y1)`,
`(x2, y2)` on `E_{a,d} : a*x^2 + y^2 = 1 + d*x^2*y^2` with nonvanishing denominators
`1 + d*x1*x2*y1*y2 ≠ 0` and `1 - d*x1*x2*y1*y2 ≠ 0`, the unified sum `(x3, y3)` lies on `E_{a,d}`. -/
theorem H1 {F : Type*} [Field F] (a d x1 y1 x2 y2 : F)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (hp : 1 + d * x1 * x2 * y1 * y2 ≠ 0)
    (hm : 1 - d * x1 * x2 * y1 * y2 ≠ 0) :
    let x3 := (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2)
    let y3 := (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2)
    a * x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2 := by
  dsimp only
  have hpoly := edAdd_poly_closure h1 h2
  set D1 := 1 + d * x1 * x2 * y1 * y2
  set D2 := 1 - d * x1 * x2 * y1 * y2
  have hD12 : D1 ^ 2 * D2 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hm)
  apply mul_right_cancel₀ hD12
  have hL : (a * ((x1 * y2 + y1 * x2) / D1) ^ 2 + ((y1 * y2 - a * x1 * x2) / D2) ^ 2) *
      (D1 ^ 2 * D2 ^ 2) =
      a * (x1 * y2 + y1 * x2) ^ 2 * D2 ^ 2 + (y1 * y2 - a * x1 * x2) ^ 2 * D1 ^ 2 := by
    field_simp [hp, hm]
  have hR : (1 + d * ((x1 * y2 + y1 * x2) / D1) ^ 2 * ((y1 * y2 - a * x1 * x2) / D2) ^ 2) *
      (D1 ^ 2 * D2 ^ 2) =
      D1 ^ 2 * D2 ^ 2 + d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 := by
    field_simp [hp, hm]
  rw [hL, hR]
  exact hpoly

/-- Named-function wrapper for `H1` in terms of `edAddX` and `edAddY`. -/
theorem edAdd_soundness {F : Type*} [Field F] (a d x1 y1 x2 y2 : F)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (hp : 1 + d * x1 * x2 * y1 * y2 ≠ 0)
    (hm : 1 - d * x1 * x2 * y1 * y2 ≠ 0) :
    a * edAddX d x1 y1 x2 y2 ^ 2 + edAddY a d x1 y1 x2 y2 ^ 2 =
      1 + d * edAddX d x1 y1 x2 y2 ^ 2 * edAddY a d x1 y1 x2 y2 ^ 2 :=
  H1 a d x1 y1 x2 y2 h1 h2 hp hm

/-- Unified doubling equals the `d`-free Bernstein-Lange doubling formula on `E_{a,d}`:
`edAddX d x y x y = (2 * x * y) / (a * x ^ 2 + y ^ 2)` and
`edAddY a d x y x y = (y ^ 2 - a * x ^ 2) / (2 - a * x ^ 2 - y ^ 2)`. -/
theorem edDbl_dfree_eq {F : Type*} [Field F] (a d x y : F)
    (h : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    edAddX d x y x y = (2 * x * y) / (a * x ^ 2 + y ^ 2) ∧
    edAddY a d x y x y = (y ^ 2 - a * x ^ 2) / (2 - a * x ^ 2 - y ^ 2) := by
  unfold edAddX edAddY
  have hd1 : 1 + d * x * x * y * y = a * x ^ 2 + y ^ 2 := by linear_combination -h
  have hd2 : 1 - d * x * x * y * y = 2 - a * x ^ 2 - y ^ 2 := by linear_combination h
  have hn1 : x * y + y * x = 2 * x * y := by ring
  have hn2 : y * y - a * x * x = y ^ 2 - a * x ^ 2 := by ring
  rw [hd1, hd2, hn1, hn2]
  exact ⟨rfl, rfl⟩

/-- `d`-free doubling soundness on `E_{a,d}` whenever `a*x^2 + y^2 ≠ 0` and `2 - a*x^2 - y^2 ≠ 0`. -/
theorem edDbl_dfree_soundness {F : Type*} [Field F] (a d x y : F)
    (h : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hp : a * x ^ 2 + y ^ 2 ≠ 0)
    (hm : 2 - a * x ^ 2 - y ^ 2 ≠ 0) :
    let x3 := (2 * x * y) / (a * x ^ 2 + y ^ 2)
    let y3 := (y ^ 2 - a * x ^ 2) / (2 - a * x ^ 2 - y ^ 2)
    a * x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2 := by
  have hdp : 1 + d * x * x * y * y ≠ 0 := by
    have : 1 + d * x * x * y * y = a * x ^ 2 + y ^ 2 := by linear_combination -h
    rw [this]
    exact hp
  have hdm : 1 - d * x * x * y * y ≠ 0 := by
    have : 1 - d * x * x * y * y = 2 - a * x ^ 2 - y ^ 2 := by linear_combination h
    rw [this]
    exact hm
  have hsound := edAdd_soundness a d x y x y h h hdp hdm
  rcases edDbl_dfree_eq a d x y h with ⟨hx, hy⟩
  simpa [hx, hy] using hsound

/-- Neutral element `(0, 1)` lies on `E_{a,d}` for every `a, d`. -/
theorem edZero_on_curve {R : Type*} [CommRing R] (a d : R) :
    a * (0 : R) ^ 2 + (1 : R) ^ 2 = 1 + d * (0 : R) ^ 2 * (1 : R) ^ 2 := by
  ring

/-- Left and right identity laws for `(0, 1)`. -/
theorem edAdd_zero_left {F : Type*} [Field F] (a d x y : F) :
    edAddX d 0 1 x y = x ∧ edAddY a d 0 1 x y = y := by
  unfold edAddX edAddY
  simp

theorem edAdd_zero_right {F : Type*} [Field F] (a d x y : F) :
    edAddX d x y 0 1 = x ∧ edAddY a d x y 0 1 = y := by
  unfold edAddX edAddY
  simp

/-- Commutativity of the unified twisted Edwards addition law. -/
theorem edAdd_comm {F : Type*} [Field F] (a d x1 y1 x2 y2 : F) :
    edAddX d x1 y1 x2 y2 = edAddX d x2 y2 x1 y1 ∧
    edAddY a d x1 y1 x2 y2 = edAddY a d x2 y2 x1 y1 := by
  unfold edAddX edAddY
  constructor <;> ring

/-- Negation `-(x, y) = (-x, y)` preserves `E_{a,d}`. -/
theorem edNeg_on_curve {R : Type*} [CommRing R] {a d x y : R}
    (h : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    a * (-x) ^ 2 + y ^ 2 = 1 + d * (-x) ^ 2 * y ^ 2 := by
  simpa [neg_sq] using h

/-- Right inverse law: `(x, y) + (-x, y) = (0, 1)` whenever `1 + d*x^2*y^2 ≠ 0`. -/
theorem edAdd_neg_right {F : Type*} [Field F] (a d x y : F)
    (h : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hden : 1 + d * x ^ 2 * y ^ 2 ≠ 0) :
    edAddX d x y (-x) y = 0 ∧ edAddY a d x y (-x) y = 1 := by
  unfold edAddX edAddY
  constructor
  · have hnum : x * y + y * -x = 0 := by ring
    rw [hnum, zero_div]
  · have hnum : y * y - a * x * -x = a * x ^ 2 + y ^ 2 := by ring
    have hden' : 1 - d * x * -x * y * y = 1 + d * x ^ 2 * y ^ 2 := by ring
    rw [hnum, hden', h, div_self hden]

/-- Negation homomorphism: `(-x1, y1) + (-x2, y2) = (-(x3), y3)`. -/
theorem edNeg_add_equivariant {F : Type*} [Field F] (a d x1 y1 x2 y2 : F) :
    edAddX d (-x1) y1 (-x2) y2 = -edAddX d x1 y1 x2 y2 ∧
    edAddY a d (-x1) y1 (-x2) y2 = edAddY a d x1 y1 x2 y2 := by
  unfold edAddX edAddY
  constructor
  · rw [← neg_div]
    congr 1 <;> ring
  · congr 1 <;> ring

/-- Order-2 point `(0, -1)` lies on `E_{a,d}` and acts by `(0, -1) + (x, y) = (-x, -y)`. -/
theorem edOrderTwo_add {F : Type*} [Field F] (a d x y : F) :
    a * (0 : F) ^ 2 + (-1 : F) ^ 2 = 1 + d * (0 : F) ^ 2 * (-1 : F) ^ 2 ∧
    edAddX d 0 (-1) x y = -x ∧
    edAddY a d 0 (-1) x y = -y := by
  unfold edAddX edAddY
  refine ⟨by ring, ?_, ?_⟩ <;> simp

/-- Division-free projective twisted Edwards addition closure over any `[CommRing R]`:
given `(X1 : Y1 : Z1)` and `(X2 : Y2 : Z2)` on `a*X^2*Z^2 + Y^2*Z^2 = Z^4 + d*X^2*Y^2`,
the standard Bernstein-Lange projective unified addition coordinates `(X3, Y3, Z3)`
satisfy `a*X3^2*Z3^2 + Y3^2*Z3^2 = Z3^4 + d*X3^2*Y3^2` with zero divisions. -/
theorem edProjAdd_closure {R : Type*} [CommRing R] {a d X1 Y1 Z1 X2 Y2 Z2 : R}
    (h1 : a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2 = Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2)
    (h2 : a * X2 ^ 2 * Z2 ^ 2 + Y2 ^ 2 * Z2 ^ 2 = Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2) :
    let A := Z1 * Z2
    let B := A ^ 2
    let C := X1 * X2
    let D := Y1 * Y2
    let E := d * C * D
    let F_ := B - E
    let G := B + E
    let X3 := A * F_ * ((X1 + Y1) * (X2 + Y2) - C - D)
    let Y3 := A * G * (D - a * C)
    let Z3 := F_ * G
    a * X3 ^ 2 * Z3 ^ 2 + Y3 ^ 2 * Z3 ^ 2 = Z3 ^ 4 + d * X3 ^ 2 * Y3 ^ 2 := by
  dsimp only
  have hmid :
      a * (Z1 * Z2 * ((Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2)) *
            ((X1 + Y1) * (X2 + Y2) - X1 * X2 - Y1 * Y2)) ^ 2 *
          (((Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2)) *
            ((Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2))) ^ 2 +
        (Z1 * Z2 * ((Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2)) *
            (Y1 * Y2 - a * (X1 * X2))) ^ 2 *
          (((Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2)) *
            ((Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2))) ^ 2 -
        ((((Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2)) *
            ((Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2))) ^ 4 +
          d * (Z1 * Z2 * ((Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2)) *
                ((X1 + Y1) * (X2 + Y2) - X1 * X2 - Y1 * Y2)) ^ 2 *
            (Z1 * Z2 * ((Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2)) *
                (Y1 * Y2 - a * (X1 * X2))) ^ 2) =
      (((Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2)) *
        ((Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2))) ^ 2 *
      (((Z1 * Z2) ^ 4 + (d * X1 * X2 * Y1 * Y2) ^ 2) *
          (a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2) *
          (a * X2 ^ 2 * Z2 ^ 2 + Y2 ^ 2 * Z2 ^ 2) -
        ((Z1 * Z2) ^ 4 - (d * X1 * X2 * Y1 * Y2) ^ 2) ^ 2 -
        d * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 4 * (a * X2 ^ 2 * Z2 ^ 2 + Y2 ^ 2 * Z2 ^ 2) ^ 2 -
        d * X2 ^ 2 * Y2 ^ 2 * Z2 ^ 4 * (a * X1 ^ 2 * Z1 ^ 2 + Y1 ^ 2 * Z1 ^ 2) ^ 2) := by
    ring
  rw [h1, h2] at hmid
  linear_combination hmid

end ECDLP.R1070
