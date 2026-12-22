import Mathlib.Tactic

namespace OkamotoExtract

theorem okamoto_rewind_extract {G : Type*} [AddCommGroup G]
    (s1 s2 t1 t2 c1 c2 : ℤ) (G0 H0 C : G)
    (h : s1 • G0 + s2 • H0 - c1 • C = t1 • G0 + t2 • H0 - c2 • C) :
    (s1 - t1) • G0 + (s2 - t2) • H0 = (c1 - c2) • C := by
  have hsub : (s1 • G0 + s2 • H0 - c1 • C) - (t1 • G0 + t2 • H0 - c2 • C) = 0 :=
    sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, sub_zsmul, ← hsub]
  abel

end OkamotoExtract
