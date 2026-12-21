import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R149_j0.1: GLV Babai Lattice Decomposition Congruence
Over any commutative ring `R`, if `a1 + b1 * lam = m1 * n` and
`a2 + b2 * lam = m2 * n`, then `(k - c1*a1 - c2*a2) + (-(c1*b1 + c2*b2))*lam = k - (c1*m1 + c2*m2)*n`.
-/

theorem glv_lattice_decomp_cong {R : Type*} [CommRing R]
    (a1 b1 a2 b2 c1 c2 m1 m2 n k lam : R)
    (hv1 : a1 + b1 * lam = m1 * n) (hv2 : a2 + b2 * lam = m2 * n) :
    (k - c1 * a1 - c2 * a2) + (-(c1 * b1 + c2 * b2)) * lam =
    k - (c1 * m1 + c2 * m2) * n := by
  calc (k - c1 * a1 - c2 * a2) + (-(c1 * b1 + c2 * b2)) * lam
      = k - c1 * (a1 + b1 * lam) - c2 * (a2 + b2 * lam) := by ring
    _ = k - c1 * (m1 * n) - c2 * (m2 * n) := by rw [hv1, hv2]
    _ = k - (c1 * m1 + c2 * m2) * n := by ring
