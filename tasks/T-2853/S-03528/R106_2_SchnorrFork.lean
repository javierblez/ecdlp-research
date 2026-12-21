import Mathlib

namespace T0104_R106_2

/-- Schnorr special soundness (forking extractor) in any `AddCommGroup`:
Two accepting transcripts `(R, e1, s1)` and `(R, e2, s2)` sharing commitment `R` satisfy
`(s1 - s2) • P = (e1 - e2) • Q`, extracting the discrete log `d = (s1 - s2) / (e1 - e2) mod r`. -/
theorem schnorr_special_soundness {G : Type*} [AddCommGroup G] (P Q R : G) (e1 e2 s1 s2 : ℤ)
    (h1 : s1 • P = R + e1 • Q) (h2 : s2 • P = R + e2 • Q) :
    (s1 - s2) • P = (e1 - e2) • Q := by
  rw [sub_zsmul, sub_zsmul, h1, h2]
  abel

end T0104_R106_2
