import Mathlib.Tactic

namespace ECDLP.R309

/-- Okamoto identification completeness: `s1 • G1 + s2 • G2 = R + c • Y`. -/
theorem okamoto_verify {G : Type*} [AddCommGroup G]
    (G1 G2 Y R : G) (x1 x2 r1 r2 c s1 s2 : ℤ)
    (hY : Y = x1 • G1 + x2 • G2) (hR : R = r1 • G1 + r2 • G2)
    (hs1 : s1 = r1 + c * x1) (hs2 : s2 = r2 + c * x2) :
    s1 • G1 + s2 • G2 = R + c • Y := by
  subst hY hR hs1 hs2
  rw [add_zsmul, add_zsmul, smul_add, ← mul_zsmul, ← mul_zsmul]
  abel

end ECDLP.R309
