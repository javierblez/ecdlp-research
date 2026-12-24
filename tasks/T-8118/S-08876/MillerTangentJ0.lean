import Mathlib.Tactic

/-!
# T-8118: `j = 0` Miller tangent-line simplification and `xT * (xT^3 - 8 * b')` doubling numerator

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R384J0` proving:
1. `ECDLP.R384J0.H2`: for any point `(xT, yT)` on `y^2 = x^3 + b'` over any commutative ring `R`,
   - constant-term simplification: `3 * xT^3 - 2 * yT^2 = yT^2 - 3 * b'`,
   - exact vanishing of the cleared-denominator tangent line `2 * yT * y - 3 * xT^2 * x + (yT^2 - 3 * b')` at `(xT, yT)`,
   - `a = 0` doubling `x`-numerator: `9 * xT^4 - 8 * xT * yT^2 = xT * (xT^3 - 8 * b')`.
2. `ECDLP.R384J0.miller_tangent_cleared_neg_2T`: exact cleared-denominator doubling
   coordinates `X2 = xT * (xT^3 - 8 * b')`, `Y2 = xT^6 + 20 * b' * xT^3 - 8 * b'^2`,
   proving both curve membership `Y2^2 = X2^3 + 64 * b' * yT^6` and exact vanishing of
   the cleared tangent line at `-[2]T`.
3. `ECDLP.R384J0.miller_tangent_divisor_factorization`: exact polynomial factorization
   proving the intersection of the tangent line with `y^2 = x^3 + b'` has a double root
   at `x = xT` and a simple root at `x = x_{2T}`, i.e. `div(L_T) = 2(T) + (-[2]T) - 3(O)`.
4. `ECDLP.R384J0.miller_tangent_field_vanishing`: field-level theorem confirming that
   for `2 * yT ≠ 0`, the affine tangent line vanishes at both `T = (xT, yT)` and `-[2]T = (x2, -y2)`.
-/

namespace ECDLP.R384J0

/-- **T-8118 target theorem `ECDLP.R384J0.H2`**:
For any point `(xT, yT)` on `y^2 = x^3 + b'` over a commutative ring `R`:
1. `3 * xT^3 - 2 * yT^2 = yT^2 - 3 * b'`,
2. the cleared-denominator tangent line `2 * yT * y - 3 * xT^2 * x + (yT^2 - 3 * b')`
   vanishes at `(xT, yT)`,
3. the `a = 0` doubling `x`-numerator satisfies `9 * xT^4 - 8 * xT * yT^2 = xT * (xT^3 - 8 * b')`. -/
theorem H2 {R : Type*} [CommRing R] (xT yT b' : R)
    (hT : yT ^ 2 = xT ^ 3 + b') :
    3 * xT ^ 3 - 2 * yT ^ 2 = yT ^ 2 - 3 * b' ∧
    2 * yT * yT - 3 * xT ^ 2 * xT + (yT ^ 2 - 3 * b') = 0 ∧
    9 * xT ^ 4 - 8 * xT * yT ^ 2 = xT * (xT ^ 3 - 8 * b') := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -3 * hT
  · linear_combination 3 * hT
  · linear_combination -8 * xT * hT

/-- Cleared-denominator doubling coordinates for `y^2 = x^3 + b'`:
with `X2 = xT * (xT^3 - 8 * b')` (denominator `4 * yT^2`) and
`Y2 = xT^6 + 20 * b' * xT^3 - 8 * b'^2` (denominator `8 * yT^3`),
1. `Y2` matches the chord-and-tangent formula `3 * xT^2 * (4 * xT * yT^2 - X2) - 8 * yT^4`,
2. `(X2, Y2)` satisfies the weighted curve equation `Y2^2 = X2^3 + 64 * b' * yT^6`,
3. the cleared-denominator Miller tangent line vanishes identically at `-[2]T` (`(X2, -Y2)`). -/
theorem miller_tangent_cleared_neg_2T {R : Type*} [CommRing R] (xT yT b' : R)
    (hT : yT ^ 2 = xT ^ 3 + b') :
    let X2 : R := xT * (xT ^ 3 - 8 * b')
    let Y2 : R := xT ^ 6 + 20 * b' * xT ^ 3 - 8 * b' ^ 2
    Y2 = 3 * xT ^ 2 * (4 * xT * yT ^ 2 - X2) - 8 * yT ^ 4 ∧
    Y2 ^ 2 = X2 ^ 3 + 64 * b' * yT ^ 6 ∧
    (-Y2) - 3 * xT ^ 2 * X2 + 4 * yT ^ 2 * (yT ^ 2 - 3 * b') = 0 := by
  dsimp only
  have hT2 : yT ^ 4 = (xT ^ 3 + b') ^ 2 := by linear_combination (yT ^ 2 + (xT ^ 3 + b')) * hT
  have hT3 : yT ^ 6 = (xT ^ 3 + b') ^ 3 := by
    calc
      yT ^ 6 = (yT ^ 2) ^ 3 := by ring
      _ = (xT ^ 3 + b') ^ 3 := by rw [hT]
  refine ⟨?_, ?_, ?_⟩
  · have h4 : yT ^ 4 = (yT ^ 2) ^ 2 := by ring
    rw [h4, hT]
    ring
  · rw [hT3]
    ring
  · have h4 : yT ^ 4 = (yT ^ 2) ^ 2 := by ring
    have hmul : 4 * yT ^ 2 * (yT ^ 2 - 3 * b') = 4 * yT ^ 4 - 12 * b' * yT ^ 2 := by ring
    rw [hmul, h4, hT]
    ring

/-- Exact divisor double-root factorization of the Miller tangent line on `y^2 = x^3 + b'`:
clearing denominators by `4 * yT^2`, the substitution of the tangent line into `y^2 - (x^3 + b')`
factors identically as `-(x - xT)^2 * (4 * yT^2 * x - xT * (xT^3 - 8 * b'))`,
certifying `div(L_T) = 2(T) + (-[2]T) - 3(O)`. -/
theorem miller_tangent_divisor_factorization {R : Type*} [CommRing R] (xT yT b' x : R)
    (hT : yT ^ 2 = xT ^ 3 + b') :
    (3 * xT ^ 2 * (x - xT) + 2 * yT ^ 2) ^ 2 - 4 * yT ^ 2 * (x ^ 3 + b') =
      -(x - xT) ^ 2 * (4 * yT ^ 2 * x - xT * (xT ^ 3 - 8 * b')) := by
  rw [hT]
  ring

/-- Field-level affine Miller tangent vanishing at both `T = (xT, yT)` and `-[2]T = (x2, -y2)`
for any field `F` with `2 * yT ≠ 0`. -/
theorem miller_tangent_field_vanishing {F : Type*} [Field F] (xT yT b' : F)
    (hT : yT ^ 2 = xT ^ 3 + b') (h2y : 2 * yT ≠ 0) :
    let lam : F := 3 * xT ^ 2 / (2 * yT)
    let x2 : F := lam ^ 2 - 2 * xT
    let y2 : F := lam * (xT - x2) - yT
    let L : F → F → F := fun x y => 2 * yT * y - 3 * xT ^ 2 * x + (yT ^ 2 - 3 * b')
    x2 = xT * (xT ^ 3 - 8 * b') / (4 * yT ^ 2) ∧
    L xT yT = 0 ∧
    L x2 (-y2) = 0 := by
  dsimp only
  have hH2 := H2 xT yT b' hT
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul h2y
  have hy : yT ≠ 0 := right_ne_zero_of_mul h2y
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  refine ⟨?_, hH2.2.1, ?_⟩
  · field_simp [h2, hy, h4]
    rw [hT]
    ring
  · have hmul : 2 * yT * (3 * xT ^ 2 / (2 * yT)) = 3 * xT ^ 2 := mul_div_cancel₀ _ h2y
    have hsimp :
        2 * yT * -(3 * xT ^ 2 / (2 * yT) * (xT - ((3 * xT ^ 2 / (2 * yT)) ^ 2 - 2 * xT)) - yT) -
          3 * xT ^ 2 * ((3 * xT ^ 2 / (2 * yT)) ^ 2 - 2 * xT) + (yT ^ 2 - 3 * b') =
        3 * yT ^ 2 - 3 * xT ^ 3 - 3 * b' := by
      linear_combination -(xT - ((3 * xT ^ 2 / (2 * yT)) ^ 2 - 2 * xT)) * hmul
    rw [hsimp]
    linear_combination 3 * hT

end ECDLP.R384J0
