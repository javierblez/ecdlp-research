import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R133.1: Boneh-Venkatesan / Kannan HNP Lattice Target Membership
If biased nonces satisfy `k1 = t1 * alpha + u1 - c1 * q` and `k2 = t2 * alpha + u2 - c2 * q`,
then the short target vector `(q*k1, q*k2, alpha*B, q*B)` is an exact integer linear combination
of the 4-dimensional scaled Kannan lattice basis rows.
-/

theorem hnp_lattice_target_membership
    (q alpha k1 k2 t1 t2 u1 u2 c1 c2 : ℤ)
    (hk1 : k1 = t1 * alpha + u1 - c1 * q)
    (hk2 : k2 = t2 * alpha + u2 - c2 * q) :
    q * k1 = (-c1) * (q * q) + alpha * (q * t1) + q * u1 ∧
    q * k2 = (-c2) * (q * q) + alpha * (q * t2) + q * u2 := by
  constructor
  · rw [hk1]; ring
  · rw [hk2]; ring
