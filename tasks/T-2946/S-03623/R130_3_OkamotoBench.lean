import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R130.3: Okamoto Witness-Indistinguishable Representation Invariance
In any AddCommGroup where `H = b • G`, shifting witness `(x1, x2)` to `(x1 - b * t, x2 + t)`
preserves the Okamoto public key `Y = x1 • G + x2 • H`.
-/

theorem okamoto_representation_invariance
    {G : Type*} [AddCommGroup G]
    (gen H : G) (x1 x2 b t : ℤ)
    (hH : H = b • gen) :
    (x1 - b * t) • gen + (x2 + t) • H = x1 • gen + x2 • H := by
  rw [hH, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  ring
