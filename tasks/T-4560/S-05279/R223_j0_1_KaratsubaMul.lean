import Mathlib.Tactic

namespace J0KaratsubaFp2Mul

theorem karatsuba_fp2_imag {R : Type*} [CommRing R] (a b c d : R) :
    (a + b) * (c + d) - a * c - b * d = a * d + b * c := by
  ring

end J0KaratsubaFp2Mul
