import Mathlib.Tactic

/-!
# T-9138 (`ECDLP.R391.H3`): exact 2-isogeny `E_d -> E'_{d-1,-1}`

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings
and fields.
-/

namespace ECDLP.R391

/-- Cleared-denominator map to `E'_{d-1,-1}`:
`X = 2*x*y/(y^2-x^2)`, `Y = (1-d*x^2*y^2)/(1+d*x^2*y^2)`. -/
def phiXn {R : Type*} [CommRing R] (x y : R) : R := 2 * x * y
def phiYn {R : Type*} [CommRing R] (d x y : R) : R :=
  1 - d * x ^ 2 * y ^ 2
def phiXDen {R : Type*} [CommRing R] (x y : R) : R := y ^ 2 - x ^ 2
def phiYDen {R : Type*} [CommRing R] (d x y : R) : R :=
  1 + d * x ^ 2 * y ^ 2

def edwardsPhiX {K : Type*} [Field K] (_d x y : K) : K :=
  2 * x * y / (y ^ 2 - x ^ 2)

def edwardsPhiY {K : Type*} [Field K] (d x y : K) : K :=
  (1 - d * x ^ 2 * y ^ 2) / (1 + d * x ^ 2 * y ^ 2)

/-- **`ECDLP.R391.H3`**: over any commutative ring, for an Edwards curve
point `x^2+y^2 = 1+d*x^2*y^2`, the cleared-denominator `X`, `Y` satisfy
the twisted Edwards target equation
`(d-1)*X^2 + Y^2 = 1 - X^2*Y^2`, and `X, Y` are invariant under
`(x,y) -> (-x,-y)`. -/
theorem H3 {R : Type*} [CommRing R] (d x y : R)
    (h : x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    let Xn := phiXn x y
    let Yn := phiYn d x y
    let A2 := phiXDen x y
    let B2 := phiYDen d x y
    (d - 1) * Xn ^ 2 * B2 ^ 2 + Yn ^ 2 * A2 ^ 2 =
        A2 ^ 2 * B2 ^ 2 - Xn ^ 2 * Yn ^ 2 ∧
      (phiXn (-x) (-y) = Xn ∧ phiYn d (-x) (-y) = Yn ∧
        phiXDen (-x) (-y) = A2 ∧ phiYDen d (-x) (-y) = B2) := by
  unfold phiXn phiYn phiXDen phiYDen
  constructor
  · have hfac :
        (d - 1) * (2 * x * y) ^ 2 * (1 + d * x ^ 2 * y ^ 2) ^ 2 +
            (1 - d * x ^ 2 * y ^ 2) ^ 2 * (y ^ 2 - x ^ 2) ^ 2 -
          ((y ^ 2 - x ^ 2) ^ 2 * (1 + d * x ^ 2 * y ^ 2) ^ 2 -
            (2 * x * y) ^ 2 * (1 - d * x ^ 2 * y ^ 2) ^ 2) =
        -(4 * d * x ^ 2 * y ^ 2 *
          (d * x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 + 1)) *
          (x ^ 2 + y ^ 2 - 1 - d * x ^ 2 * y ^ 2) := by ring
    have hzero : (d - 1) * (2 * x * y) ^ 2 *
          (1 + d * x ^ 2 * y ^ 2) ^ 2 +
        (1 - d * x ^ 2 * y ^ 2) ^ 2 * (y ^ 2 - x ^ 2) ^ 2 -
        ((y ^ 2 - x ^ 2) ^ 2 * (1 + d * x ^ 2 * y ^ 2) ^ 2 -
          (2 * x * y) ^ 2 * (1 - d * x ^ 2 * y ^ 2) ^ 2) = 0 := by
      rw [hfac]
      have hh : x ^ 2 + y ^ 2 - 1 - d * x ^ 2 * y ^ 2 = 0 := by
        linear_combination h
      rw [hh, mul_zero]
    exact sub_eq_zero.mp hzero
  · exact ⟨by ring, by ring, by ring, by ring⟩

/-- Field-level target curve preservation whenever the two denominators
are nonzero. -/
theorem H3_field_curve {K : Type*} [Field K] (d x y : K)
    (h : x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hA : y ^ 2 - x ^ 2 ≠ 0) (hB : 1 + d * x ^ 2 * y ^ 2 ≠ 0) :
    (d - 1) * (edwardsPhiX d x y) ^ 2 + (edwardsPhiY d x y) ^ 2 =
      1 - (edwardsPhiX d x y) ^ 2 * (edwardsPhiY d x y) ^ 2 := by
  have hbase := (H3 d x y h).1
  unfold phiXn phiYn phiXDen phiYDen at hbase
  unfold edwardsPhiX edwardsPhiY
  field_simp [hA, hB]
  linear_combination hbase

/-- Field-level kernel check: `(0,1)` and `(0,-1)` are both mapped to
`(0,1)`. -/
theorem H3_kernel {K : Type*} [Field K] (d : K) :
    edwardsPhiX d 0 1 = 0 ∧ edwardsPhiY d 0 1 = 1 ∧
    edwardsPhiX d 0 (-1) = 0 ∧ edwardsPhiY d 0 (-1) = 1 := by
  unfold edwardsPhiX edwardsPhiY
  norm_num

end ECDLP.R391
