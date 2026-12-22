import Mathlib.Tactic

namespace MuSigRewindExtract

theorem musig_rewind_extract {G : Type*} [AddCommGroup G]
    (s1 s2 c1 c2 : ℤ) (G0 X : G)
    (h : s1 • G0 - c1 • X = s2 • G0 - c2 • X) :
    (s1 - s2) • G0 = (c1 - c2) • X := by
  have hsub : (s1 • G0 - c1 • X) - (s2 • G0 - c2 • X) = 0 := sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, ← hsub]
  abel

end MuSigRewindExtract
