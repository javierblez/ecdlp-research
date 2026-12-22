import Mathlib.Tactic

namespace ECDLP.R272

/-- Okamoto special-soundness witness extraction from two forked transcripts:
    `(s1a - s1b) • G1 + (s2a - s2b) • G2 = (c1 - c2) • Q`. -/
theorem okamoto_special_soundness {G : Type*} [AddCommGroup G]
    (G1 G2 Q R : G) (c1 c2 s1a s2a s1b s2b : ℤ)
    (ha : s1a • G1 + s2a • G2 = R + c1 • Q)
    (hb : s1b • G1 + s2b • G2 = R + c2 • Q) :
    (s1a - s1b) • G1 + (s2a - s2b) • G2 = (c1 - c2) • Q := by
  have hre : (s1a - s1b) • G1 + (s2a - s2b) • G2 =
      (s1a • G1 + s2a • G2) - (s1b • G1 + s2b • G2) := by
    rw [sub_zsmul, sub_zsmul]; abel
  rw [hre, ha, hb, sub_zsmul]
  abel

end ECDLP.R272
