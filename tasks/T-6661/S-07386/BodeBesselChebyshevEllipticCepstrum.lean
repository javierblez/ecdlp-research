import Mathlib.Tactic

/-!
# Bode Plot Gain, Bessel Filter, Chebyshev Filter, Elliptic Filter, and Cepstrum

Five analog/digital-filter and spectral-analysis theorems:
1. Bode cascade magnitude-squared multiplicativity.
2. Bessel all-pass polynomial identity.
3. Chebyshev Type-I passband ripple bounds.
4. Elliptic filter evenness in frequency.
5. Cepstrum homomorphic additivity.
-/

namespace BodeBesselChebyshevEllipticCepstrum

theorem bode_mag_mul {K : Type*} [CommRing K] (r1 i1 r2 i2 : K) :
    (r1 * r2 - i1 * i2) ^ 2 + (r1 * i2 + i1 * r2) ^ 2 =
      (r1 ^ 2 + i1 ^ 2) * (r2 ^ 2 + i2 ^ 2) := by
  ring

theorem bessel_allpass_id {K : Type*} [CommRing K] (s : K) :
    (1 - s ^ 2) ^ 2 + (2 * s) ^ 2 = (1 + s ^ 2) ^ 2 := by
  ring

theorem chebyshev_ripple_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e T : K) (hT : |T| ≤ 1) :
    let H := 1 / (1 + e ^ 2 * T ^ 2)
    1 / (1 + e ^ 2) ≤ H ∧ H ≤ 1 := by
  dsimp only
  have hT2 : T ^ 2 ≤ 1 := by rw [← sq_abs T]; nlinarith [abs_nonneg T]
  have he2 : 0 ≤ e ^ 2 := sq_nonneg e
  have hd : 0 < 1 + e ^ 2 * T ^ 2 := by nlinarith [sq_nonneg T]
  exact ⟨div_le_div_of_nonneg_left one_pos.le hd (by nlinarith),
    (div_le_one hd).mpr (by nlinarith [sq_nonneg T])⟩

theorem elliptic_even_freq {K : Type*} [Field K] (a b c d w : K) :
    (a + b * (-w) ^ 2) / (c + d * (-w) ^ 2) = (a + b * w ^ 2) / (c + d * w ^ 2) := by
  congr 1 <;> ring

theorem cepstrum_additive {K : Type*} [AddCommGroup K] (L : K → K)
    (hadd : ∀ x y, L (x + y) = L x + L y) (a b c : K) :
    L (a + b + c) = L a + L b + L c := by
  rw [hadd, hadd]

end BodeBesselChebyshevEllipticCepstrum
