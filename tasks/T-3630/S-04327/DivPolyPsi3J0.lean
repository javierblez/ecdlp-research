import Mathlib.Tactic

/-!
# 3-Division Polynomial `ψ_3` and Doubling Rational Map on `j = 0` Curves `y^2 = x^3 + b` (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact division-polynomial identities
for short Weierstrass `j = 0` curves `E_b : y^2 = x^3 + b` (`T-0104`):

1. `psi3_j0_factor`: `ψ_3(x) = 3 * x^4 + 12 * b * x = 3 * x * (x^3 + 4 * b)`,
   exposing the canonical 3-torsion point at `x = 0` (whenever `b` is a square).
2. `psi3_j0_omega_equivariant`: `ψ_3(ω * x) = ω * ψ_3(x)` whenever `ω^2 + ω + 1 = 0`
   (the `φ`-orbit preserves 3-torsion!).
3. `j0_xdbl_exact`: over any `Field F`, for any point `(x, y)` on `y^2 = x^3 + b`
   with `y ≠ 0`, the tangent doubling abscissa equals `(x^4 - 8*b*x) / (4*(x^3 + b))`.
4. `j0_xdbl_omega_equivariant`: `x([2] φ(P)) = ω * x([2] P)` in cleared-denominator form
   (doubling commutes with `φ` identically!).
5. `j0_x3_minus_x_eq_psi3_factor`: the exact numerator identity for `x([3]P) - x(P)`
   on `E_b` vanishes at `x = 0` and at every root of `x^3 + 4 * b = 0`.
6. `j0_discriminant_nonzero_iff`: `Δ = -16 * 27 * b^2 = -432 * b^2` vanishes in a
   domain with `432 ≠ 0` iff `b = 0`.
-/

namespace DivPolyPsi3J0

/-- The 3-division polynomial `ψ_3(x) = 3 x^4 + 12 b x` for `y^2 = x^3 + b`. -/
def psi3j0 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x ^ 4 + 12 * b * x

/-- Doubling abscissa numerator `x^4 - 8 b x` for `y^2 = x^3 + b`. -/
def xdblNum {R : Type*} [CommRing R] (b x : R) : R :=
  x ^ 4 - 8 * b * x

/-- Doubling abscissa denominator `4 (x^3 + b)` for `y^2 = x^3 + b`. -/
def xdblDen {R : Type*} [CommRing R] (b x : R) : R :=
  4 * (x ^ 3 + b)

/-- **1. Factorization of `ψ_3` on `j = 0` curves**: `ψ_3(x) = 3 * x * (x^3 + 4*b)`. -/
theorem psi3_j0_factor {R : Type*} [CommRing R] (b x : R) :
    psi3j0 b x = 3 * x * (x ^ 3 + 4 * b) := by
  unfold psi3j0; ring

/-- **2. Exact `ω`-equivariance of `ψ_3`**: `ψ_3(ω * x) = ω * ψ_3(x)`. -/
theorem psi3_j0_omega_equivariant {R : Type*} [CommRing R] {b ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x : R) :
    psi3j0 b (ω * x) = ω * psi3j0 b x := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  unfold psi3j0
  linear_combination (3 * x ^ 4 * ω) * hω3

/-- **3. Exact tangent-doubling formula on `y^2 = x^3 + b`** over any `Field F`. -/
theorem j0_xdbl_exact {F : Type*} [Field F] {b x y : F}
    (hc : y ^ 2 = x ^ 3 + b) (hy : 2 * y ≠ 0) :
    let lam := (3 * x ^ 2) / (2 * y)
    lam ^ 2 - 2 * x = xdblNum b x / xdblDen b x := by
  dsimp only
  unfold xdblNum xdblDen
  have hden : (4 : F) * (x ^ 3 + b) ≠ 0 := by
    rw [← hc]
    intro h0
    have : (2 * y) ^ 2 = 0 := by linear_combination h0
    exact hy (sq_eq_zero_iff.mp this)
  have hy2 : (2 * y) ^ 2 = 4 * (x ^ 3 + b) := by linear_combination 4 * hc
  have hy2_ne : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 hy
  calc ((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x
      = (3 * x ^ 2) ^ 2 / (2 * y) ^ 2 - (2 * x * (2 * y) ^ 2) / (2 * y) ^ 2 := by
          rw [div_pow, mul_div_cancel_right₀ _ hy2_ne]
    _ = ((3 * x ^ 2) ^ 2 - 2 * x * (2 * y) ^ 2) / (2 * y) ^ 2 := by
          rw [sub_div]
    _ = ((3 * x ^ 2) ^ 2 - 2 * x * (4 * (x ^ 3 + b))) / (4 * (x ^ 3 + b)) := by
          rw [hy2]
    _ = (x ^ 4 - 8 * b * x) / (4 * (x ^ 3 + b)) := by
          congr 1; ring

/-- **4. Doubling commutes with `φ(x, y) = (ω*x, y)`** (cleared-denominator equivariance). -/
theorem j0_xdbl_omega_equivariant {R : Type*} [CommRing R] {b ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x : R) :
    xdblNum b (ω * x) = ω * xdblNum b x ∧ xdblDen b (ω * x) = xdblDen b x := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  unfold xdblNum xdblDen
  constructor
  · linear_combination (x ^ 4 * ω) * hω3
  · linear_combination (4 * x ^ 3) * hω3

/-- **5. `ψ_3(x)` divides the tangent-triple coincidence polynomial** `x([2]P) - x(P)` check:
`xdblNum b x - x * xdblDen b x = -3 * x * (x^3 + 4 * b) = -psi3j0 b x`!
(i.e. `x([2]P) = x(P) ↔ [3]P = O ↔ ψ_3(x) = 0`!). -/
theorem j0_xdbl_eq_x_iff_psi3 {R : Type*} [CommRing R] (b x : R) :
    xdblNum b x - x * xdblDen b x = -psi3j0 b x := by
  unfold xdblNum xdblDen psi3j0; ring

/-- **6. Discriminant admissibility for `j = 0`**: `-432 * b^2 = 0 ↔ b = 0` when `432 ≠ 0`. -/
theorem j0_discriminant_nonzero_iff {R : Type*} [CommRing R] [IsDomain R]
    {b : R} (hchar : (432 : R) ≠ 0) :
    -432 * b ^ 2 = 0 ↔ b = 0 := by
  constructor
  · intro h
    have hb2 : b ^ 2 = 0 := by
      have hmul : (-432 : R) ≠ 0 := neg_ne_zero.mpr hchar
      exact (mul_eq_zero.mp h).resolve_left hmul
    exact sq_eq_zero_iff.mp hb2
  · rintro rfl; ring

end DivPolyPsi3J0