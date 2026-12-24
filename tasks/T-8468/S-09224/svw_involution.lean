import Mathlib.Tactic

/-!
# T-8468 companion: SVW t ↦ -t involution and CM β-equivariance

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R406J0`
proving `ECDLP.R406J0.H3` over an arbitrary commutative ring: with
`D1 = 2(1+t^2)`, `X1 = -z(1+t^2) - 2 s z t`,
`X2 = -z(1+t^2) + 2 s z t`,
`X3 = 3 z^3 (1-t^2)^2 - 4 y0^2 (1+t^2)^2`,
`D3 = 3 z^2 (1-t^2)^2`, the hypotheses `y0^2 = z^3 + b`, `s^2 = -3`,
`beta^2 + beta + 1 = 0` imply:
(1) `t ↦ -t` swaps `X1` and `X2` and fixes `X3` (and `D1`, `D3`);
(2) replacing `z` by `beta*z` preserves `y0^2 = z^3 + b`, scales `X1`, `X2`
by `beta`, fixes `X3`, and scales `D3` by `beta^2`, so over a field the three
rational abscissae `X1/D1`, `X2/D1`, `X3/D3` all scale by `beta`.
-/

namespace ECDLP.R406J0

variable {R : Type*}

section CommRing

variable [CommRing R]

/-- First SVW denominator `D1 = 2(1+t^2)`. -/
def svwD1 (t : R) : R := 2 * (1 + t ^ 2)

/-- First SVW abscissa numerator
`X1 = -z(1+t^2) - 2 s z t`. -/
def svwX1 (z s t : R) : R := -z * (1 + t ^ 2) - 2 * s * z * t

/-- Second SVW abscissa numerator
`X2 = -z(1+t^2) + 2 s z t`. -/
def svwX2 (z s t : R) : R := -z * (1 + t ^ 2) + 2 * s * z * t

/-- Third SVW abscissa numerator
`X3 = 3 z^3 (1-t^2)^2 - 4 y0^2 (1+t^2)^2`. -/
def svwX3 (z y0 t : R) : R :=
  3 * z ^ 3 * (1 - t ^ 2) ^ 2 - 4 * y0 ^ 2 * (1 + t ^ 2) ^ 2

/-- Third SVW denominator `D3 = 3 z^2 (1-t^2)^2`. -/
def svwD3 (z t : R) : R := 3 * z ^ 2 * (1 - t ^ 2) ^ 2

/-- **T-8468 target theorem `ECDLP.R406J0.H3`**: the `t ↦ -t` involution and
the CM `β` basepoint rotation act on the cleared SVW abscissa
numerators/denominators as stated. -/
theorem H3 (b z y0 s beta t : R)
    (hy : y0 ^ 2 = z ^ 3 + b)
    (_hs : s ^ 2 = -3)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    let z' : R := beta * z
    y0 ^ 2 = z' ^ 3 + b ∧
    svwX1 z s (-t) = svwX2 z s t ∧
    svwX2 z s (-t) = svwX1 z s t ∧
    svwX3 z y0 (-t) = svwX3 z y0 t ∧
    svwD1 (-t) = svwD1 t ∧
    svwD3 z (-t) = svwD3 z t ∧
    svwX1 z' s t = beta * svwX1 z s t ∧
    svwX2 z' s t = beta * svwX2 z s t ∧
    svwX3 z' y0 t = svwX3 z y0 t ∧
    svwD3 z' t = beta ^ 2 * svwD3 z t := by
  intro z'
  have hbeta3 : beta ^ 3 = 1 := by
    have h : beta ^ 3 = 1 + (beta - 1) * (beta ^ 2 + beta + 1) := by ring
    rw [h, hbeta]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [z', svwX1, svwX2, svwX3, svwD1, svwD3]
  · rw [hy, mul_pow, hbeta3]
    ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · rw [show (beta * z) ^ 3 = beta ^ 3 * z ^ 3 by ring, hbeta3]
    ring
  · ring

end CommRing

section Field

variable [Field R]

/-- Rational (field-valued) SVW abscissae `x1 = X1/D1`, `x2 = X2/D1`,
`x3 = X3/D3`. -/
def svwAbscissa1 (z s t : R) : R := svwX1 z s t / svwD1 t
def svwAbscissa2 (z s t : R) : R := svwX2 z s t / svwD1 t
def svwAbscissa3 (z y0 t : R) : R := svwX3 z y0 t / svwD3 z t

/-- **Field-valued form of `ECDLP.R406J0.H3`**: rotating the basepoint
`z ↦ beta z` scales all three rational SVW abscissae by `beta`. -/
theorem H3_abscissa_beta_scaling (b z y0 s beta t : R)
    (_hy : y0 ^ 2 = z ^ 3 + b)
    (_hs : s ^ 2 = -3)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    svwAbscissa1 (beta * z) s t = beta * svwAbscissa1 z s t ∧
    svwAbscissa2 (beta * z) s t = beta * svwAbscissa2 z s t ∧
    svwAbscissa3 (beta * z) y0 t = beta * svwAbscissa3 z y0 t := by
  have hbeta3 : beta ^ 3 = 1 := by
    have h : beta ^ 3 = 1 + (beta - 1) * (beta ^ 2 + beta + 1) := by ring
    rw [h, hbeta]
    ring
  have hb2inv : (beta ^ 2)⁻¹ = beta := by
    have hmul : beta ^ 2 * beta = 1 := by
      rw [← pow_succ]
      simpa using hbeta3
    exact inv_eq_of_mul_eq_one_right hmul
  have hX1 : svwX1 (beta * z) s t = beta * svwX1 z s t := by
    simp only [svwX1]
    ring
  have hX2 : svwX2 (beta * z) s t = beta * svwX2 z s t := by
    simp only [svwX2]
    ring
  have hX3 : svwX3 (beta * z) y0 t = svwX3 z y0 t := by
    simp only [svwX3]
    rw [show (beta * z) ^ 3 = beta ^ 3 * z ^ 3 by ring, hbeta3]
    ring
  have hD3 : svwD3 (beta * z) t = beta ^ 2 * svwD3 z t := by
    simp only [svwD3]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [svwAbscissa1, svwD1, hX1]
    ring
  · simp only [svwAbscissa2, svwD1, hX2]
    ring
  · simp only [svwAbscissa3, hX3, hD3, div_eq_mul_inv, mul_inv_rev]
    rw [hb2inv]
    ring

end Field

end ECDLP.R406J0
