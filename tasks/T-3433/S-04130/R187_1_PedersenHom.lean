import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# R187.1: Pedersen Commitment Additive Homomorphism
Proves in any `AddCommGroup G` that
`(m1 • G0 + r1 • H) + (m2 • G0 + r2 • H) = (m1 + m2) • G0 + (r1 + r2) • H`.
-/

theorem pedersen_homomorphic_add {G : Type*} [AddCommGroup G] (G0 H : G) (m1 r1 m2 r2 : ℤ) :
    (m1 • G0 + r1 • H) + (m2 • G0 + r2 • H) = (m1 + m2) • G0 + (r1 + r2) • H := by
  rw [add_zsmul, add_zsmul]; abel
