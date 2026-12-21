import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R116.3: Batch-Linear KZG Polynomial Commitment Homomorphism
In any AddCommGroup, given two commitments `C1 = f1 • G` and `C2 = f2 • G` and batch challenge `r`,
the random linear combination satisfies `C1 + r • C2 = (f1 + r * f2) • G`.
-/

theorem kzg_batch_commit_homomorphism
    {G : Type*} [AddCommGroup G]
    (gen C1 C2 : G) (f1 f2 r : ℤ)
    (h1 : C1 = f1 • gen) (h2 : C2 = f2 • gen) :
    C1 + r • C2 = (f1 + r * f2) • gen := by
  rw [h1, h2, ← mul_zsmul, ← add_zsmul]
