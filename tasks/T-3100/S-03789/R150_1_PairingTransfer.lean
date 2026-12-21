import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R150.1: Bilinear Pairing MOV Transfer & DDH Reduction
For any bilinear map `e : G -> G -> M` into a commutative ring `M`,
`e (a • P) (b • Q) = (e P Q) ^ (a * b)`.
-/

theorem bilinear_mov_dlog_transfer {G M : Type*} [AddCommGroup G] [CommRing M]
    (e : G → G → M) (P Q : G) (a b : ℕ)
    (hl : ∀ x y (n : ℕ), e (n • x) y = (e x y) ^ n)
    (hr : ∀ x y (n : ℕ), e x (n • y) = (e x y) ^ n) :
    e (a • P) (b • Q) = (e P Q) ^ (a * b) := by
  rw [hl, hr, ← pow_mul, mul_comm b a]
