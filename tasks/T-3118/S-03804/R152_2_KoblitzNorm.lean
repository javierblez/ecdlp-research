import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R152.2: Koblitz Z[tau] Endomorphism Norm
Over any commutative ring `R` with `tau^2 - mu*tau + 2 = 0`, the norm
`(a + b*tau) * (a + b*(mu - tau)) = a^2 + mu*a*b + 2*b^2`.
-/

theorem koblitz_tau_norm {R : Type*} [CommRing R] (tau mu a b : R)
    (htau : tau ^ 2 - mu * tau + 2 = 0) :
    (a + b * tau) * (a + b * (mu - tau)) = a ^ 2 + mu * a * b + 2 * b ^ 2 := by
  calc (a + b * tau) * (a + b * (mu - tau))
      = a ^ 2 + mu * a * b + 2 * b ^ 2 - b ^ 2 * (tau ^ 2 - mu * tau + 2) := by ring
    _ = a ^ 2 + mu * a * b + 2 * b ^ 2 - b ^ 2 * 0 := by rw [htau]
    _ = a ^ 2 + mu * a * b + 2 * b ^ 2 := by ring
