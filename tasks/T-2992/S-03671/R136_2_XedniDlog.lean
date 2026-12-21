import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R136.2: Xedni Calculus ECDLP Relation Extraction
In any AddCommGroup `E`, if `c1 • P + c2 • Q = 0` and `Q = d • P`, then `(c1 + c2 * d) • P = 0`
(yielding `d ≡ -c1 * c2⁻¹ (mod r)` whenever `gcd(c2, r) = 1`).
-/

theorem xedni_mod_p_dlog_extraction
    {E : Type*} [AddCommGroup E]
    (P Q : E) (c1 c2 d : ℤ)
    (hrel : c1 • P + c2 • Q = 0)
    (hQ : Q = d • P) :
    (c1 + c2 * d) • P = 0 := by
  rw [add_zsmul, mul_zsmul, ← hQ]
  exact hrel
