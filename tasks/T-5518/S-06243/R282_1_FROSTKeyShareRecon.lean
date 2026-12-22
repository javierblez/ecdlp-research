import Mathlib.Tactic

namespace ECDLP.R282

/-- FROST Lagrange public-key share reconstruction `l1 • Y1 + l2 • Y2 = Y`. -/
theorem frost_key_recon {G : Type*} [AddCommGroup G]
    (P Y1 Y2 Y : G) (s1 s2 s l1 l2 : ℤ)
    (hY1 : Y1 = s1 • P) (hY2 : Y2 = s2 • P) (hY : Y = s • P)
    (hls : l1 * s1 + l2 * s2 = s) :
    l1 • Y1 + l2 • Y2 = Y := by
  subst hY1 hY2 hY
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, hls]

end ECDLP.R282
