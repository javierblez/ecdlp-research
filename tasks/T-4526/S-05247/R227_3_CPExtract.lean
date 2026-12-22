import Mathlib.Tactic

namespace ChaumPedersenExtract

theorem chaum_pedersen_extract {G : Type*} [AddCommGroup G]
    (s1 s2 c1 c2 : ℤ) (G0 P : G)
    (h : s1 • G0 + c1 • P = s2 • G0 + c2 • P) :
    (s1 - s2) • G0 = (c2 - c1) • P := by
  have hsub : (s1 • G0 + c1 • P) - (s2 • G0 + c2 • P) = 0 := sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, ← hsub]
  abel

end ChaumPedersenExtract
