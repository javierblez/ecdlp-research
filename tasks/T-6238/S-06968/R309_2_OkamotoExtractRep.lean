import Mathlib.Tactic

namespace ECDLP.R309

/-- Okamoto 2-transcript special-soundness witness extraction `(s1 - s1')•G1 + (s2 - s2')•G2 = (c - c')•Y`. -/
theorem okamoto_extract_rep {G : Type*} [AddCommGroup G]
    (G1 G2 Y R : G) (s1 s2 s1p s2p c cp : ℤ)
    (h1 : s1 • G1 + s2 • G2 = R + c • Y)
    (h2 : s1p • G1 + s2p • G2 = R + cp • Y) :
    (s1 - s1p) • G1 + (s2 - s2p) • G2 = (c - cp) • Y := by
  calc (s1 - s1p) • G1 + (s2 - s2p) • G2
      = (s1 • G1 + s2 • G2) - (s1p • G1 + s2p • G2) := by
          rw [sub_zsmul, sub_zsmul]; abel
    _ = (R + c • Y) - (R + cp • Y) := by rw [h1, h2]
    _ = (c - cp) • Y := by rw [sub_zsmul]; abel

end ECDLP.R309
