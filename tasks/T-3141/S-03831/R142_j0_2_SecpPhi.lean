import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R142_j0.2: secp256k1 G_6 Automorphism Orbit Closure
Over any commutative ring `R`, if `beta^3 = 1` and `y^2 = x^3 + 7`, then both
`(beta*x, y)` and `(beta*x, -y)` lie on `y^2 = x^3 + 7`.
-/

theorem secp256k1_endo_on_curve {R : Type*} [CommRing R] (beta x y : R)
    (hbeta : beta ^ 3 = 1) (hcur : y ^ 2 = x ^ 3 + 7) :
    y ^ 2 = (beta * x) ^ 3 + 7 ∧ (-y) ^ 2 = (beta * x) ^ 3 + 7 := by
  have h1 : y ^ 2 = (beta * x) ^ 3 + 7 := by
    calc y ^ 2 = x ^ 3 + 7 := hcur
      _ = 1 * x ^ 3 + 7 := by ring
      _ = beta ^ 3 * x ^ 3 + 7 := by rw [hbeta]
      _ = (beta * x) ^ 3 + 7 := by ring
  refine ⟨h1, ?_⟩
  calc (-y) ^ 2 = y ^ 2 := by ring
    _ = (beta * x) ^ 3 + 7 := h1
