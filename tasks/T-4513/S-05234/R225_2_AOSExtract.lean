import Mathlib.Tactic

namespace RingSigAOSExtract

theorem aos_rewind_extract {G : Type*} [AddCommGroup G]
    (x k s1 s2 c1 c2 : ℤ) (G0 : G)
    (h1 : s1 • G0 + c1 • (x • G0) = k • G0)
    (h2 : s2 • G0 + c2 • (x • G0) = k • G0) :
    (s1 - s2) • G0 = (c2 - c1) • (x • G0) := by
  have heq : s1 • G0 + c1 • (x • G0) = s2 • G0 + c2 • (x • G0) := h1.trans h2.symm
  have hsub : (s1 • G0 + c1 • (x • G0)) - (s2 • G0 + c2 • (x • G0)) = 0 := sub_eq_zero.mpr heq
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul]
  rw [← hsub]
  abel

end RingSigAOSExtract
