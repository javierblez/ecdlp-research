import Mathlib.Tactic

namespace ECDLP.R307

/-- Linkable Ring Signature double-sign / nonce-reuse key-image extraction identity. -/
theorem double_sign_link_extract {G : Type*} [AddCommGroup G]
    (G0 H0 P I : G) (x k c1 c2 s1 s2 : ℤ)
    (hP : P = x • G0) (hI : I = x • H0)
    (hs1 : s1 = k + c1 * x) (hs2 : s2 = k + c2 * x) :
    ((s1 - s2) • G0 = (c1 - c2) • P) ∧ ((s1 - s2) • H0 = (c1 - c2) • I) := by
  subst hP hI hs1 hs2
  constructor
  · rw [← mul_zsmul]; congr 1; ring
  · rw [← mul_zsmul]; congr 1; ring

end ECDLP.R307
