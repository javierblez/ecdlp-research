import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R117.2: Stealth Private-Key Spendability Consistency
In any AddCommGroup, if `B = b • G` and `p_priv = b + h`, then `p_priv • G = B + h • G`.
-/

theorem stealth_privkey_matches_pubkey
    {G : Type*} [AddCommGroup G]
    (gen B : G) (b h p_priv : ℤ)
    (hB : B = b • gen) (hp : p_priv = b + h) :
    p_priv • gen = B + h • gen := by
  rw [hp, hB, add_zsmul]
