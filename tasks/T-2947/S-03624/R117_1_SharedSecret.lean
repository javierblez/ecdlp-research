import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R117.1: Dual-Key Stealth Address ECDH Scan-Key Symmetry
In any AddCommGroup, if `S = s • G` and `R = r • G`, then `r • S = s • R`.
-/

theorem stealth_shared_secret_match
    {G : Type*} [AddCommGroup G]
    (gen S R : G) (r s : ℤ)
    (hS : S = s • gen) (hR : R = r • gen) :
    r • S = s • R := by
  rw [hS, hR, ← mul_zsmul, ← mul_zsmul, mul_comm]
