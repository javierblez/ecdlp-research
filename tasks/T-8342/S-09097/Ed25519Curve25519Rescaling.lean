import Mathlib.Tactic

/-!
# T-8342 companion: a = -1 birational rescaling deriving Ed25519 from Curve25519

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R367`
proving `ECDLP.R367.H3`: the exact arithmetic identity
`486664 * (-121665) = (-486660) * 121666`, and the rescaling law
`u |-> c*u` with `c^2 = -a`, `a*d' = -d` mapping
`a*u^2 + v^2 = 1 + d*u^2*v^2` onto
`-(c*u)^2 + v^2 = 1 + d'*(c*u)^2*v^2`.
-/

namespace ECDLP.R367

/-- **T-8342 target theorem `ECDLP.R367.H3`**: exact Curve25519-to-Ed25519
parameter identity and `a = -1` birational rescaling. -/
theorem H3 {R : Type*} [CommRing R] (a c d d' u v : R)
    (hc : c ^ 2 = -a) (had : a * d' = -d)
    (hE : a * u ^ 2 + v ^ 2 = 1 + d * u ^ 2 * v ^ 2) :
    (486664 : ℤ) * (-121665) = (-486660 : ℤ) * 121666 ∧
    -(c * u) ^ 2 + v ^ 2 = 1 + d' * (c * u) ^ 2 * v ^ 2 := by
  constructor
  · norm_num
  · rw [mul_pow, hc]
    have hleft : -(-a * u ^ 2) + v ^ 2 = a * u ^ 2 + v ^ 2 := by ring
    rw [hleft, hE]
    linear_combination u ^ 2 * v ^ 2 * had

/-- The exact integer parameter identity underlying the derived Ed25519
coefficient `d = -121665 / 121666` from Montgomery `A = 486662`. -/
theorem ed25519_parameter_identity :
    (486664 : ℤ) * (-121665) = (-486660 : ℤ) * 121666 := by
  norm_num

/-- Rescaling preserves the twisted Edwards equation in cross-multiplied form. -/
theorem rescaling_curve_identity {R : Type*} [CommRing R] (a c d d' u v : R)
    (hc : c ^ 2 = -a) (had : a * d' = -d)
    (hE : a * u ^ 2 + v ^ 2 = 1 + d * u ^ 2 * v ^ 2) :
    -(c * u) ^ 2 + v ^ 2 = 1 + d' * (c * u) ^ 2 * v ^ 2 := by
  rw [mul_pow, hc]
  have hleft : -(-a * u ^ 2) + v ^ 2 = a * u ^ 2 + v ^ 2 := by ring
  rw [hleft, hE]
  linear_combination u ^ 2 * v ^ 2 * had

end ECDLP.R367
