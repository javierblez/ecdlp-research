import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R129.3: RFC 9381 ECVRF Deterministic Output Uniqueness
In any AddCommGroup, for fixed secret key `x` and hash-to-curve point `H`,
any two valid VRF outputs `Gamma1 = x • H` and `Gamma2 = x • H` are equal (`Gamma1 = Gamma2`).
-/

theorem ecvrf_gamma_uniqueness
    {G : Type*} [AddCommGroup G]
    (H Gamma1 Gamma2 : G) (x : ℤ)
    (h1 : Gamma1 = x • H) (h2 : Gamma2 = x • H) :
    Gamma1 = Gamma2 := by
  rw [h1, h2]
