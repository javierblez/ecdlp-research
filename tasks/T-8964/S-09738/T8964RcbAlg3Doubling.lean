import Mathlib.Tactic

namespace ECDLP.R384

/-- Exact 31-step Renes–Costello–Batina (EUROCRYPT 2016) Algorithm 3:
complete projective point doubling on `E_{a, b} : Y^2 * Z = X^3 + a * X * Z^2 + b * Z^3`
over an arbitrary commutative ring `R`, with `b3 = 3 * b`. -/
def rcbAlg3 {R : Type*} [CommRing R] (a b X Y Z : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X * X
  let t1 := Y * Y
  let t2 := Z * Z
  let t3 := X * Y
  let t3 := t3 + t3
  let Z3 := X * Z
  let Z3 := Z3 + Z3
  let X3 := a * Z3
  let Y3 := b3 * t2
  let Y3 := X3 + Y3
  let X3 := t1 - Y3
  let Y3 := t1 + Y3
  let Y3 := X3 * Y3
  let X3 := t3 * X3
  let Z3 := b3 * Z3
  let t2 := a * t2
  let t3 := t0 - t2
  let t3 := a * t3
  let t3 := t3 + Z3
  let Z3 := t0 + t0
  let t0 := Z3 + t0
  let t0 := t0 + t2
  let t0 := t0 * t3
  let Y3 := Y3 + t0
  let t2 := Y * Z
  let t2 := t2 + t2
  let t0 := t2 * t3
  let X3 := X3 - t0
  let Z3 := t2 * t1
  let Z3 := Z3 + Z3
  let Z3 := Z3 + Z3
  (X3, Y3, Z3)

def rcbAlg3X {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  (rcbAlg3 a b X Y Z).1

def rcbAlg3Y {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  (rcbAlg3 a b X Y Z).2.1

def rcbAlg3Z {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  (rcbAlg3 a b X Y Z).2.2

/-- Exact algebraic closed forms for the 31-step RCB Algorithm 3 coordinates. -/
theorem rcb3_closed_forms {R : Type*} [CommRing R] (a b X Y Z : R) :
    rcbAlg3X a b X Y Z =
      2 * X * Y * (Y ^ 2 - (2 * a * X * Z + 3 * b * Z ^ 2)) -
        2 * Y * Z * (a * (X ^ 2 - a * Z ^ 2) + 6 * b * X * Z) ∧
    rcbAlg3Y a b X Y Z =
      (Y ^ 2 - (2 * a * X * Z + 3 * b * Z ^ 2)) *
        (Y ^ 2 + (2 * a * X * Z + 3 * b * Z ^ 2)) +
        (3 * X ^ 2 + a * Z ^ 2) * (a * (X ^ 2 - a * Z ^ 2) + 6 * b * X * Z) ∧
    rcbAlg3Z a b X Y Z = 8 * Y ^ 3 * Z := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rcbAlg3X, rcbAlg3Y, rcbAlg3Z, rcbAlg3] <;> ring

/-- Main target theorem `ECDLP.R384.H1`: over any commutative ring `R`,
Renes–Costello–Batina Algorithm 3 preserves the projective short-Weierstrass
curve equation `Y^2 * Z = X^3 + a * X * Z^2 + b * Z^3` unconditionally
(without any `2 ≠ 0`, `Y ≠ 0`, or `Z ≠ 0` hypothesis). -/
theorem H1 {R : Type*} [CommRing R] (a b X Y Z : R)
    (hE : Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) :
    let X3 := rcbAlg3X a b X Y Z
    let Y3 := rcbAlg3Y a b X Y Z
    let Z3 := rcbAlg3Z a b X Y Z
    Y3 ^ 2 * Z3 = X3 ^ 3 + a * X3 * Z3 ^ 2 + b * Z3 ^ 3 := by
  dsimp only
  simp only [rcbAlg3X, rcbAlg3Y, rcbAlg3Z, rcbAlg3]
  linear_combination
    (8 * Y ^ 9
      - 504 * b * Y ^ 7 * Z ^ 2
      - 648 * b ^ 2 * Y ^ 5 * Z ^ 4
      - 2592 * b ^ 2 * X ^ 3 * Y ^ 3 * Z ^ 3
      - 648 * b ^ 3 * Y ^ 3 * Z ^ 6
      - 120 * a * X * Y ^ 7 * Z
      + 432 * a * b * X * Y ^ 5 * Z ^ 3
      - 864 * a * b * X ^ 4 * Y ^ 3 * Z ^ 2
      - 216 * a * b ^ 2 * X * Y ^ 3 * Z ^ 5
      + 144 * a ^ 2 * X ^ 2 * Y ^ 5 * Z ^ 2
      - 72 * a ^ 2 * X ^ 5 * Y ^ 3 * Z
      + 1008 * a ^ 2 * b * X ^ 2 * Y ^ 3 * Z ^ 4
      - 144 * a ^ 3 * Y ^ 5 * Z ^ 4
      + 144 * a ^ 3 * X ^ 3 * Y ^ 3 * Z ^ 3
      - 144 * a ^ 3 * b * Y ^ 3 * Z ^ 6
      - 168 * a ^ 4 * X * Y ^ 3 * Z ^ 5) * hE

/-- Degree-4 projective scaling homogeneity of RCB Algorithm 3. -/
theorem rcb3_homogeneity {R : Type*} [CommRing R] (a b X Y Z u : R) :
    rcbAlg3 a b (u * X) (u * Y) (u * Z) =
      (u ^ 4 * rcbAlg3X a b X Y Z,
       u ^ 4 * rcbAlg3Y a b X Y Z,
       u ^ 4 * rcbAlg3Z a b X Y Z) := by
  simp only [rcbAlg3X, rcbAlg3Y, rcbAlg3Z, rcbAlg3]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Point at infinity `(0 : Y : 0)` maps to `(0 : Y^4 : 0)`; in particular `(0 : 1 : 0)` is fixed. -/
theorem rcb3_infinity {R : Type*} [CommRing R] (a b Y : R) :
    rcbAlg3 a b 0 Y 0 = (0, Y ^ 4, 0) := by
  simp only [rcbAlg3]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem rcb3_infinity_unit {R : Type*} [CommRing R] (a b : R) :
    rcbAlg3 a b 0 1 0 = (0, 1, 0) := by
  rw [rcb3_infinity]
  simp

/-- Exact 2-torsion doubling (`Y = 0`): `X3 = 0`, `Z3 = 0`, and on the curve
`Z^2 * Y3 = -(3 * X^2 + a * Z^2)^3`, which is nonzero at every smooth 2-torsion point
so RCB Algorithm 3 maps every 2-torsion point to a valid projective infinity `(0 : Y3 : 0)`. -/
theorem rcb3_two_torsion {R : Type*} [CommRing R] (a b X Z : R)
    (hT : 0 = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) :
    rcbAlg3X a b X 0 Z = 0 ∧
    rcbAlg3Z a b X 0 Z = 0 ∧
    Z ^ 2 * rcbAlg3Y a b X 0 Z = -(3 * X ^ 2 + a * Z ^ 2) ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rcbAlg3X, rcbAlg3]; ring
  · simp only [rcbAlg3Z, rcbAlg3]; ring
  · simp only [rcbAlg3Y, rcbAlg3]
    linear_combination (-27 * X ^ 3 - 3 * a * X * Z ^ 2 + 9 * b * Z ^ 3) * hT

/-- Cleared-denominator CommRing agreement between RCB Algorithm 3 and standard
projective tangent doubling formulas (no division or nonzero hypotheses). -/
theorem rcb3_affine_cleared {R : Type*} [CommRing R] (a b X Y Z : R)
    (hE : Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) :
    let S := 3 * X ^ 2 + a * Z ^ 2
    Z * rcbAlg3X a b X Y Z = 2 * Y * (S ^ 2 - 8 * X * Y ^ 2 * Z) ∧
    Z ^ 2 * rcbAlg3Y a b X Y Z =
      S * (12 * X * Y ^ 2 * Z - S ^ 2) - 8 * Y ^ 4 * Z ^ 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [rcbAlg3X, rcbAlg3]
    linear_combination (18 * X * Y) * hE
  · simp only [rcbAlg3Y, rcbAlg3]
    linear_combination (9 * Y ^ 2 * Z - 27 * X ^ 3 - 3 * a * X * Z ^ 2 + 9 * b * Z ^ 3) * hE

/-- Field-level exact agreement between `rcbAlg3 a b x y 1` and affine tangent doubling
for every non-2-torsion affine point `(x, y)` over any field `K` of characteristic `≠ 2`. -/
theorem rcb3_affine_field {K : Type*} [Field K] (a b x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hE : y ^ 2 = x ^ 3 + a * x + b) :
    let lam := (3 * x ^ 2 + a) / (2 * y)
    let x2 := lam ^ 2 - 2 * x
    let y2 := lam * (x - x2) - y
    rcbAlg3Z a b x y 1 ≠ 0 ∧
    rcbAlg3X a b x y 1 / rcbAlg3Z a b x y 1 = x2 ∧
    rcbAlg3Y a b x y 1 / rcbAlg3Z a b x y 1 = y2 := by
  dsimp only
  have hE1 : y ^ 2 * 1 = x ^ 3 + a * x * 1 ^ 2 + b * 1 ^ 3 := by
    linear_combination hE
  have hcl := rcb3_affine_cleared a b x y 1 hE1
  have hX : rcbAlg3X a b x y 1 = 2 * y * ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) := by
    simpa using hcl.1
  have hY : rcbAlg3Y a b x y 1 =
      (3 * x ^ 2 + a) * (12 * x * y ^ 2 - (3 * x ^ 2 + a) ^ 2) - 8 * y ^ 4 := by
    simpa using hcl.2
  have hZ : rcbAlg3Z a b x y 1 = 8 * y ^ 3 := by
    have hcf := (rcb3_closed_forms a b x y 1).2.2
    simpa using hcf
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hZne : rcbAlg3Z a b x y 1 ≠ 0 := by
    rw [hZ]
    exact mul_ne_zero h8 (pow_ne_zero 3 hy)
  refine ⟨hZne, ?_, ?_⟩
  · rw [hX, hZ]
    field_simp [h2, hy, h8]
    ring
  · rw [hY, hZ]
    field_simp [h2, hy, h8]
    ring

end ECDLP.R384
