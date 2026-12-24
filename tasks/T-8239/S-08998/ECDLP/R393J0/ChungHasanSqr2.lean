import Mathlib.Tactic

namespace ECDLP.R393J0

/--
Main theorem `ECDLP.R393J0.H2`: Chung–Hasan SQR2 cubic squaring polynomial identity
modulo `v^3 - ξ` over any `CommRing R`.
With `s0 = a0^2`, `s1 = 2*a0*a1`, `s2 = (a0 - a1 + a2)^2`, `s3 = 2*a1*a2`, `s4 = a2^2`:
`(a0 + a1*v + a2*v^2)^2 - ((s0 + ξ*s3) + (s1 + ξ*s4)*v + (s1 + s2 + s3 - s0 - s4)*v^2)
  = (v^3 - ξ) * (2*a1*a2 + a2^2*v)`.
-/
theorem H2 {R : Type*} [CommRing R] (a0 a1 a2 xi v : R) :
    let s0 : R := a0 ^ 2
    let s1 : R := 2 * a0 * a1
    let s2 : R := (a0 - a1 + a2) ^ 2
    let s3 : R := 2 * a1 * a2
    let s4 : R := a2 ^ 2
    (a0 + a1 * v + a2 * v ^ 2) ^ 2 -
      ((s0 + xi * s3) + (s1 + xi * s4) * v + (s1 + s2 + s3 - s0 - s4) * v ^ 2) =
      (v ^ 3 - xi) * (2 * a1 * a2 + a2 ^ 2 * v) := by
  dsimp only
  ring

/--
Quotient-ring specialization of Chung–Hasan SQR2 in `F_{p^6} = F_{p^2}[v]/(v^3 - ξ)`:
whenever `v^3 = ξ`, `(a0 + a1*v + a2*v^2)^2` equals
`(s0 + ξ*s3) + (s1 + ξ*s4)*v + (s1 + s2 + s3 - s0 - s4)*v^2`, using `3S + 2M` in `F_{p^2}`.
-/
theorem chung_hasan_sqr2_quotient {R : Type*} [CommRing R] (a0 a1 a2 xi v : R)
    (hv : v ^ 3 = xi) :
    let s0 : R := a0 ^ 2
    let s1 : R := 2 * a0 * a1
    let s2 : R := (a0 - a1 + a2) ^ 2
    let s3 : R := 2 * a1 * a2
    let s4 : R := a2 ^ 2
    (a0 + a1 * v + a2 * v ^ 2) ^ 2 =
      (s0 + xi * s3) + (s1 + xi * s4) * v + (s1 + s2 + s3 - s0 - s4) * v ^ 2 := by
  have h := H2 a0 a1 a2 xi v
  have hv0 : v ^ 3 - xi = 0 := sub_eq_zero.mpr hv
  rw [hv0, zero_mul] at h
  exact sub_eq_zero.mp h

/--
6M Karatsuba multiplication in `F_{p^2}[v]/(v^3 - ξ)` over any `CommRing R`:
reduces 9 `F_{p^2}`-multiplications to 6 (`v0, v1, v2, t01, t02, t12`).
-/
theorem fp6_karatsuba_6m {R : Type*} [CommRing R] (a0 a1 a2 b0 b1 b2 xi v : R)
    (hv : v ^ 3 = xi) :
    let v0 : R := a0 * b0
    let v1 : R := a1 * b1
    let v2 : R := a2 * b2
    let t01 : R := (a0 + a1) * (b0 + b1) - v0 - v1
    let t02 : R := (a0 + a2) * (b0 + b2) - v0 - v2
    let t12 : R := (a1 + a2) * (b1 + b2) - v1 - v2
    (a0 + a1 * v + a2 * v ^ 2) * (b0 + b1 * v + b2 * v ^ 2) =
      (v0 + xi * t12) + (t01 + xi * v2) * v + (t02 + v1) * v ^ 2 := by
  dsimp only
  linear_combination (a1 * b2 + a2 * b1 + a2 * b2 * v) * hv

/--
Cubic adjugate-norm inversion identity in `F_{p^2}[v]/(v^3 - ξ)`:
setting `A = a0^2 - ξ*a1*a2`, `B = ξ*a2^2 - a0*a1`, `C = a1^2 - a0*a2`, and
`N = a0*A + ξ*(a2*B + a1*C)`, proves `(a0 + a1*v + a2*v^2)*(A + B*v + C*v^2) = N`
whenever `v^3 = ξ`, reducing `F_{p^6}` inversion to a single `F_{p^2}` inversion.
-/
theorem fp6_cubic_norm_inversion {R : Type*} [CommRing R] (a0 a1 a2 xi v : R)
    (hv : v ^ 3 = xi) :
    let A : R := a0 ^ 2 - xi * a1 * a2
    let B : R := xi * a2 ^ 2 - a0 * a1
    let C : R := a1 ^ 2 - a0 * a2
    let N : R := a0 * A + xi * (a2 * B + a1 * C)
    (a0 + a1 * v + a2 * v ^ 2) * (A + B * v + C * v ^ 2) = N := by
  dsimp only
  linear_combination (a2 * (xi * a2 ^ 2 - a0 * a1) + a1 * (a1 ^ 2 - a0 * a2) +
    a2 * (a1 ^ 2 - a0 * a2) * v) * hv

end ECDLP.R393J0
