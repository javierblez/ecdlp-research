import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring

namespace ECDLP.R965.GLVOrbit

/-- Primitive cube root of unity in a commutative ring with beta^2 + beta + 1 = 0. -/
class CubeRootOfUnity (R : Type*) [CommRing R] where
  beta : R
  beta_sq_add_beta_add_one : beta^2 + beta + 1 = 0

variable {R : Type*} [CommRing R] [c : CubeRootOfUnity R]

lemma beta_cubed_eq_one : c.beta^3 = 1 := by
  have h : (c.beta - 1) * (c.beta^2 + c.beta + 1) = c.beta^3 - 1 := by ring
  rw [c.beta_sq_add_beta_add_one, mul_zero] at h
  have h2 : c.beta^3 - 1 = 0 := h.symm
  exact eq_of_sub_eq_zero h2

lemma phi_cube_eq_id (x : R) : c.beta * (c.beta * (c.beta * x)) = x := by
  calc c.beta * (c.beta * (c.beta * x)) = (c.beta^3) * x := by ring
  _ = 1 * x := by rw [beta_cubed_eq_one]
  _ = x := one_mul x

end ECDLP.R965.GLVOrbit
