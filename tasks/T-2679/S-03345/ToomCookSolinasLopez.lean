import Mathlib

/-!
# Toom-Cook (`Toom-3`, 1963) 5-Point Multiplication, Solinas (1999) NIST P-224 Prime Reduction,
# & López-Dahab (CHES 1999) Binary-Curve Projective Doubling in Lean 4 + Mathlib

Self-contained machine-checked formalization of three high-speed cryptographic arithmetic
foundations:

1. **Toom-Cook (`Toom-3`, Toom 1963 / Cook 1966 / Bodrato-Zanoni 2007) Multiplication**:
   - **Division-Free `6`-Scaled Exact Reconstruction (`toom3_ring_exact`)**:
     over ANY `[CommRing R]`, the 5 point evaluations `v0 = C(0), v1 = C(1), vm1 = C(-1),
     vm2 = C(-2), vinf = C(∞)` uniquely determine `6 * c0, ..., 6 * c4` reconstructing
     `6 * (a0 + a1*B + a2*B^2) * (b0 + b1*B + b2*B^2)` identically!
   - **Exact Field 5-Multiplication Reconstruction (`toom3_field_exact`)**:
     over ANY `[Field F]` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, Toom-3 recovers the EXACT
     degree-4 product `A(B) * B(B)` from 5 multiplications!

2. **Solinas (1999 / NIST FIPS 186-4) Generalized Mersenne Prime Reduction**:
   - **General Trinomial Solinas Reduction (`solinas_trinomial_reduce`)**:
     for ANY Solinas prime/modulus `p = B^m - B^k + 1` in any quotient ring (`B^m = B^k - 1`),
     `lo + hi * B^m = lo + hi * B^k - hi`.
   - **Exact NIST P-224 (`p = t^7 - t^3 + 1`, `t = 2^32`) 14-Limb Reduction (`solinas_p224_reduction_exact`)**:
     in ANY `[CommRing R]` satisfying `t^7 = t^3 - 1`, any 14-limb product `∑_{i=0}^{13} c_i * t^i`
     equals the exact NIST FIPS 186-4 5-vector reduction `s1 + s2 + s3 - d1 - d2`!

3. **López-Dahab (CHES 1999) Binary-Curve Projective Coordinates (`Y^2 + X*Y*Z = X^3*Z + a*X^2*Z^2 + b*Z^4`)**:
   - **Characteristic-2 Projective Doubling Curve Closure (`lopez_dahab_double_on_curve`)**:
     over ANY characteristic-2 `[CommRing R]` (`(2 : R) = 0`, modeling `GF(2^m)` such as NIST B-233),
     `Z3 = X1^2 * Z1^2`, `X3 = X1^4 + b * Z1^4`, `Y3 = b * Z1^4 * Z3 + X3 * (a * Z3 + Y1^2 + b * Z1^4)`
     SATISFIES **`Y3^2 + X3 * Y3 * Z3 = X3^3 * Z3 + a * X3^2 * Z3^2 + b * Z3^4`** identically!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace ToomCookSolinasLopez

/-! ### Section 1: Toom-Cook (`Toom-3`) 5-Point Polynomial Multiplication -/

/-- **Toom-3 Division-Free `6`-Scaled Exact Reconstruction**:
    over ANY `[CommRing R]`, evaluating degree-2 polynomials `A(x) = a0 + a1*x + a2*x^2` and
    `B(x) = b0 + b1*x + b2*x^2` at `{0, 1, -1, -2, ∞}` yields exact integer-scaled product
    coefficients reconstructing `6 * A(W) * B(W)` for ANY radix `W : R`! -/
theorem toom3_ring_exact {R : Type*} [CommRing R] (a0 a1 a2 b0 b1 b2 W : R) :
    let v0 := a0 * b0
    let v1 := (a0 + a1 + a2) * (b0 + b1 + b2)
    let vm1 := (a0 - a1 + a2) * (b0 - b1 + b2)
    let vm2 := (a0 - 2 * a1 + 4 * a2) * (b0 - 2 * b1 + 4 * b2)
    let vinf := a2 * b2
    let sc0 := 6 * v0
    let sc1 := vm2 + 3 * v0 + 2 * v1 - 6 * vm1 - 12 * vinf
    let sc2 := 3 * v1 + 3 * vm1 - 6 * v0 - 6 * vinf
    let sc3 := -vm2 - 3 * v0 + v1 + 3 * vm1 + 12 * vinf
    let sc4 := 6 * vinf
    sc0 + sc1 * W + sc2 * W ^ 2 + sc3 * W ^ 3 + sc4 * W ^ 4 =
      6 * ((a0 + a1 * W + a2 * W ^ 2) * (b0 + b1 * W + b2 * W ^ 2)) := by
  dsimp only
  ring

/-- **Toom-3 Exact Field 5-Multiplication Reconstruction**:
    over ANY `[Field F]` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, dividing the Bodrato-Zanoni
    interpolants by `6` recovers `(a0 + a1*W + a2*W^2) * (b0 + b1*W + b2*W^2)` identically! -/
theorem toom3_field_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (a0 a1 a2 b0 b1 b2 W : F) :
    let v0 := a0 * b0
    let v1 := (a0 + a1 + a2) * (b0 + b1 + b2)
    let vm1 := (a0 - a1 + a2) * (b0 - b1 + b2)
    let vm2 := (a0 - 2 * a1 + 4 * a2) * (b0 - 2 * b1 + 4 * b2)
    let vinf := a2 * b2
    let c0 := v0
    let c1 := (vm2 + 3 * v0 + 2 * v1 - 6 * vm1 - 12 * vinf) / 6
    let c2 := (v1 + vm1 - 2 * v0 - 2 * vinf) / 2
    let c3 := (-vm2 - 3 * v0 + v1 + 3 * vm1 + 12 * vinf) / 6
    let c4 := vinf
    c0 + c1 * W + c2 * W ^ 2 + c3 * W ^ 3 + c4 * W ^ 4 =
      (a0 + a1 * W + a2 * W ^ 2) * (b0 + b1 * W + b2 * W ^ 2) := by
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h3
  dsimp only
  field_simp [h2, h6]
  ring

/-! ### Section 2: Solinas (1999 / NIST FIPS 186-4) Generalized Mersenne Reduction -/

/-- **General Solinas Trinomial Reduction (`B^m = B^k - 1`)**:
    in ANY `[CommRing R]` where `B ^ m = B ^ k - 1`, folding the upper half `hi * B ^ m`
    into `lo` yields `lo + hi * B ^ m = lo + hi * B ^ k - hi`. -/
theorem solinas_trinomial_reduce {R : Type*} [CommRing R] (B lo hi : R) (m k : ℕ)
    (hsol : B ^ m = B ^ k - 1) :
    lo + hi * B ^ m = lo + hi * B ^ k - hi := by
  rw [hsol]
  ring

/-- **NIST P-224 (`p = 2^224 - 2^96 + 1`, `t = 2^32`) Exact 14-Limb Solinas Reduction**:
    in ANY `[CommRing R]` satisfying `t ^ 7 = t ^ 3 - 1`, any 14-limb product
    `∑_{i=0}^{13} c_i * t^i` equals the exact NIST FIPS 186-4 5-vector reduction
    `s1 + s2 + s3 - d1 - d2`! -/
theorem solinas_p224_reduction_exact {R : Type*} [CommRing R]
    (t c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : R)
    (hp224 : t ^ 7 = t ^ 3 - 1) :
    let full := c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 + c6 * t ^ 6 +
      c7 * t ^ 7 + c8 * t ^ 8 + c9 * t ^ 9 + c10 * t ^ 10 + c11 * t ^ 11 + c12 * t ^ 12 + c13 * t ^ 13
    let s1 := c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 + c6 * t ^ 6
    let s2 := c7 * t ^ 3 + c8 * t ^ 4 + c9 * t ^ 5 + c10 * t ^ 6
    let s3 := c11 * t ^ 3 + c12 * t ^ 4 + c13 * t ^ 5
    let d1 := c7 + c8 * t + c9 * t ^ 2 + c10 * t ^ 3 + c11 * t ^ 4 + c12 * t ^ 5 + c13 * t ^ 6
    let d2 := c11 + c12 * t + c13 * t ^ 2
    full = s1 + s2 + s3 - d1 - d2 := by
  dsimp only
  linear_combination
    (c7 + c8 * t + c9 * t ^ 2 + c10 * t ^ 3 + c11 * (t ^ 4 + 1) + c12 * (t ^ 5 + t) +
      c13 * (t ^ 6 + t ^ 2)) * hp224

/-! ### Section 3: López-Dahab (CHES 1999) Binary-Curve Projective Doubling -/

/-- **López-Dahab (CHES 1999) Binary-Curve Projective Doubling Curve Closure**:
    over ANY characteristic-2 `[CommRing R]` (`(2 : R) = 0`, modeling `GF(2^m)`), if `(X1, Y1, Z1)`
    lies on `Y^2 + X*Y*Z = X^3*Z + a*X^2*Z^2 + b*Z^4`, then the López-Dahab doubled point
    `(X3, Y3, Z3) = (X1^4 + b*Z1^4, b*Z1^4*Z3 + X3*(a*Z3 + Y1^2 + b*Z1^4), X1^2*Z1^2)`
    SATISFIES **`Y3^2 + X3 * Y3 * Z3 = X3^3 * Z3 + a * X3^2 * Z3^2 + b * Z3^4`** identically! -/
theorem lopez_dahab_double_on_curve {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (a b X1 Y1 Z1 : R)
    (hcurve : Y1 ^ 2 + X1 * Y1 * Z1 = X1 ^ 3 * Z1 + a * X1 ^ 2 * Z1 ^ 2 + b * Z1 ^ 4) :
    let Z3 := X1 ^ 2 * Z1 ^ 2
    let X3 := X1 ^ 4 + b * Z1 ^ 4
    let Y3 := b * Z1 ^ 4 * Z3 + X3 * (a * Z3 + Y1 ^ 2 + b * Z1 ^ 4)
    Y3 ^ 2 + X3 * Y3 * Z3 = X3 ^ 3 * Z3 + a * X3 ^ 2 * Z3 ^ 2 + b * Z3 ^ 4 := by
  intro Z3 X3 Y3
  have hadd2 : ∀ u : R, u + u = 0 := fun u => by linear_combination u * h2
  have hsq : ∀ u v : R, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v => by
    linear_combination u * v * h2
  have h4 : Y1 ^ 4 + Z3 * Y1 ^ 2 = X1 ^ 6 * Z1 ^ 2 + a ^ 2 * X1 ^ 4 * Z1 ^ 4 + b ^ 2 * Z1 ^ 8 := by
    have hs := congrArg (· ^ 2) hcurve
    rw [hsq, hsq, hsq] at hs
    dsimp only [Z3]
    linear_combination hs
  set U := b * Z1 ^ 4 * Z3 + X3 * a * Z3 + X3 * b * Z1 ^ 4
  have hY3 : Y3 = U + X3 * Y1 ^ 2 := by
    dsimp only [Y3, U]
    ring
  have hU2 : U ^ 2 = (b * Z1 ^ 4 * Z3) ^ 2 + (X3 * a * Z3) ^ 2 + (X3 * b * Z1 ^ 4) ^ 2 := by
    dsimp only [U]
    rw [hsq, hsq]
  have hLHS : Y3 ^ 2 + X3 * Y3 * Z3 = U ^ 2 + X3 * Z3 * U + X3 ^ 2 * (Y1 ^ 4 + Z3 * Y1 ^ 2) := by
    rw [hY3, hsq]
    ring
  rw [hLHS, hU2, h4]
  have hcancel1 : (X3 * a * Z3) ^ 2 + X3 ^ 2 * (a ^ 2 * X1 ^ 4 * Z1 ^ 4) = 0 := by
    have heq : X3 ^ 2 * (a ^ 2 * X1 ^ 4 * Z1 ^ 4) = (X3 * a * Z3) ^ 2 := by
      dsimp only [Z3]; ring
    rw [heq, hadd2]
  have hcancel2 : (X3 * b * Z1 ^ 4) ^ 2 + X3 ^ 2 * (b ^ 2 * Z1 ^ 8) = 0 := by
    have heq : X3 ^ 2 * (b ^ 2 * Z1 ^ 8) = (X3 * b * Z1 ^ 4) ^ 2 := by ring
    rw [heq, hadd2]
  have htermB : (b * Z1 ^ 4 * Z3) ^ 2 + X3 * Z3 * (b * Z1 ^ 4 * Z3) = b * Z3 ^ 4 := by
    have hX3b : b * Z1 ^ 4 + X3 = X1 ^ 4 := by
      dsimp only [X3]
      calc b * Z1 ^ 4 + (X1 ^ 4 + b * Z1 ^ 4) = X1 ^ 4 + (b * Z1 ^ 4 + b * Z1 ^ 4) := by ring
        _ = X1 ^ 4 + 0 := by rw [hadd2]
        _ = X1 ^ 4 := add_zero _
    calc (b * Z1 ^ 4 * Z3) ^ 2 + X3 * Z3 * (b * Z1 ^ 4 * Z3)
        = b * Z1 ^ 4 * Z3 ^ 2 * (b * Z1 ^ 4 + X3) := by ring
      _ = b * Z1 ^ 4 * Z3 ^ 2 * X1 ^ 4 := by rw [hX3b]
      _ = b * Z3 ^ 4 := by dsimp only [Z3]; ring
  have htermX3 : X3 * Z3 * (X3 * b * Z1 ^ 4) + X3 ^ 2 * (X1 ^ 6 * Z1 ^ 2) = X3 ^ 3 * Z3 := by
    dsimp only [X3, Z3]; ring
  have htermA : X3 * Z3 * (X3 * a * Z3) = a * X3 ^ 2 * Z3 ^ 2 := by ring
  dsimp only [U]
  linear_combination hcancel1 + hcancel2 + htermB + htermX3 + htermA

end ToomCookSolinasLopez
