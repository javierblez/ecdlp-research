import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R136.1: Xedni Calculus Reduction-Mod-p Homomorphism Soundness
If `pi : Etilde ->+ E` is the reduction-mod-p group homomorphism from a lifted curve
`Etilde(Q)` to `E(F_p)`, then any integer dependency `c1 • Pt + c2 • Qt = 0` on `Etilde(Q)`
maps directly to `c1 • pi Pt + c2 • pi Qt = 0` on `E(F_p)`.
-/

theorem xedni_reduction_homomorphism
    {Etilde E : Type*} [AddCommGroup Etilde] [AddCommGroup E]
    (pi : Etilde →+ E) (Pt Qt : Etilde) (c1 c2 : ℤ)
    (hrel : c1 • Pt + c2 • Qt = 0) :
    c1 • pi Pt + c2 • pi Qt = 0 := by
  calc c1 • pi Pt + c2 • pi Qt
      = pi (c1 • Pt) + pi (c2 • Qt) := by rw [map_zsmul, map_zsmul]
    _ = pi (c1 • Pt + c2 • Qt) := by rw [map_add]
    _ = pi 0 := by rw [hrel]
    _ = 0 := map_zero pi
