import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R147.2: Weierstrass Negation Involution
Over any commutative ring `R`, `(-y)^2 = y^2` and `-(-y) = y`, so point
negation `(x, y) ↦ (x, -y)` is an order-2 automorphism of `y^2 = x^3 + a*x + b`.
-/

theorem weierstrass_negation_involution {R : Type*} [CommRing R] (y : R) :
    (-y) ^ 2 = y ^ 2 ∧ -(-y) = y := by
  exact ⟨by ring, by ring⟩
