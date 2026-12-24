import Mathlib.Tactic

namespace ECDLP.R393J0

/--
Main theorem `ECDLP.R393J0.H3`: 6-multiplication Karatsuba cubic multiplication
identity modulo `v^3 - ξ` in `F_{p^6} = F_{p^2}[v]/(v^3 - ξ)` over any `CommRing R`.
With `v0 = a0*b0`, `v1 = a1*b1`, `v2 = a2*b2`,
`t01 = (a0 + a1)*(b0 + b1) - v0 - v1`,
`t02 = (a0 + a2)*(b0 + b2) - v0 - v2`,
`t12 = (a1 + a2)*(b1 + b2) - v1 - v2`, proves:
`(a0 + a1*v + a2*v^2)*(b0 + b1*v + b2*v^2) - ((v0 + ξ*t12) + (t01 + ξ*v2)*v + (t02 + v1)*v^2)
  = (v^3 - ξ) * ((a1*b2 + a2*b1) + (a2*b2)*v)`.
-/
theorem H3 {R : Type*} [CommRing R] (a0 a1 a2 b0 b1 b2 xi v : R) :
    let v0 : R := a0 * b0
    let v1 : R := a1 * b1
    let v2 : R := a2 * b2
    let t01 : R := (a0 + a1) * (b0 + b1) - v0 - v1
    let t02 : R := (a0 + a2) * (b0 + b2) - v0 - v2
    let t12 : R := (a1 + a2) * (b1 + b2) - v1 - v2
    (a0 + a1 * v + a2 * v ^ 2) * (b0 + b1 * v + b2 * v ^ 2) -
      ((v0 + xi * t12) + (t01 + xi * v2) * v + (t02 + v1) * v ^ 2) =
      (v ^ 3 - xi) * ((a1 * b2 + a2 * b1) + (a2 * b2) * v) := by
  dsimp only
  ring

/--
Quotient-ring specialization in `F_{p^6} = F_{p^2}[v]/(v^3 - ξ)`:
under `v^3 = ξ`, 6M Karatsuba computes the exact product in `F_{p^6}`.
-/
theorem fp6_karatsuba_quotient {R : Type*} [CommRing R] (a0 a1 a2 b0 b1 b2 xi v : R)
    (hv : v ^ 3 = xi) :
    let v0 : R := a0 * b0
    let v1 : R := a1 * b1
    let v2 : R := a2 * b2
    let t01 : R := (a0 + a1) * (b0 + b1) - v0 - v1
    let t02 : R := (a0 + a2) * (b0 + b2) - v0 - v2
    let t12 : R := (a1 + a2) * (b1 + b2) - v1 - v2
    (a0 + a1 * v + a2 * v ^ 2) * (b0 + b1 * v + b2 * v ^ 2) =
      (v0 + xi * t12) + (t01 + xi * v2) * v + (t02 + v1) * v ^ 2 := by
  have h := H3 a0 a1 a2 b0 b1 b2 xi v
  have hv0 : v ^ 3 - xi = 0 := sub_eq_zero.mpr hv
  rw [hv0, zero_mul] at h
  exact sub_eq_zero.mp h

/--
5-multiplication sparse cubic product (used for Miller-loop line-function steps
where `b2 = 0`) in `F_{p^2}[v]/(v^3 - ξ)` over any `CommRing R`.
-/
theorem fp6_sparse_5m_mul {R : Type*} [CommRing R] (a0 a1 a2 b0 b1 xi v : R)
    (hv : v ^ 3 = xi) :
    let v0 : R := a0 * b0
    let v1 : R := a1 * b1
    let t01 : R := (a0 + a1) * (b0 + b1) - v0 - v1
    (a0 + a1 * v + a2 * v ^ 2) * (b0 + b1 * v) =
      (v0 + xi * (a2 * b1)) + t01 * v + (a2 * b0 + v1) * v ^ 2 := by
  dsimp only
  linear_combination (a2 * b1) * hv

/--
Top-level `F_{p^12} = F_{p^6}[w]/(w^2 - v)` 3M Karatsuba identity over any `CommRing R`:
combines with 6M `F_{p^6}` and 3M `F_{p^2}` Karatsuba for `3 * 6 * 3 = 54` base
`F_p`-multiplications (vs `144` schoolbook).
-/
theorem fp12_karatsuba_top {R : Type*} [CommRing R] (A0 A1 B0 B1 v w : R) :
    let m0 : R := A0 * B0
    let m1 : R := A1 * B1
    let m2 : R := (A0 + A1) * (B0 + B1)
    (A0 + A1 * w) * (B0 + B1 * w) - ((m0 + v * m1) + (m2 - m0 - m1) * w) =
      (w ^ 2 - v) * m1 := by
  dsimp only
  ring

end ECDLP.R393J0
