import Mathlib.Tactic

namespace TaprootTweakExtract

theorem taproot_rewind_extract {G : Type*} [AddCommGroup G]
    (s1 s2 c1 c2 : ℤ) (G0 Q : G)
    (h : s1 • G0 - c1 • Q = s2 • G0 - c2 • Q) :
    (s1 - s2) • G0 = (c1 - c2) • Q := by
  have hsub : (s1 • G0 - c1 • Q) - (s2 • G0 - c2 • Q) = 0 := sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, ← hsub]
  abel

end TaprootTweakExtract
