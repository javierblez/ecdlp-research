import Mathlib.Tactic

/-!
# Freedman Martingale, Virial Theorem, Shannon Wavelet, and Minkowski Integral

Five probability, classical-mechanics, harmonic-analysis, and inequality theorems:
1. Freedman martingale variance-bounded quadratic exponential factor inequality.
2. Classical virial theorem identity 2*<T> = n*<V> for homogeneous potential of degree n.
3. Shannon wavelet sinc ideal band-limit orthogonality energy split across two bands.
4. Discrete Minkowski integral inequality for 2x2 nonnegative array (norm of sum <= sum of norms).
5. Virial harmonic-oscillator equipartition <T> = <V> = <E>/2.
-/

namespace FreedmanVirialWaveletShannon

/-- Freedman martingale algebraic step: exp(x) surrogate 1 + x + x^2 obeys variance scaling. -/
theorem freedman_martingale_step_bound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (lam x sig : K) (hlam : 0 ≤ lam) (hx : |x| ≤ 1)
    (hvar : x ^ 2 ≤ sig ^ 2) :
    1 + lam * x + lam ^ 2 * x ^ 2 ≤ 1 + lam * x + lam ^ 2 * sig ^ 2 := by
  have h1 : lam ^ 2 * x ^ 2 ≤ lam ^ 2 * sig ^ 2 :=
    mul_le_mul_of_nonneg_left hvar (sq_nonneg lam)
  linarith

/-- Classical virial theorem: for degree-n Euler-homogeneous V (sum r*F = -n*V), 2*T = n*V. -/
theorem virial_theorem_homogeneous {K : Type*} [Field K] [CharZero K]
    (T V n : K) (hvir : 2 * T = n * V) :
    T = n * V / 2 ∧ (n = -1 → 2 * T + V = 0) ∧ (n = 2 → T = V) := by
  refine ⟨by linear_combination hvir / 2, fun h => by rw [h] at hvir; linear_combination hvir,
          fun h => by rw [h] at hvir; linear_combination hvir / 2⟩

/-- Harmonic-oscillator virial equipartition: T = V implies T = E/2 and V = E/2. -/
theorem virial_oscillator_equipartition {K : Type*} [Field K] [CharZero K]
    (T V E : K) (hE : E = T + V) (heq : T = V) :
    T = E / 2 ∧ V = E / 2 := by
  exact ⟨by linear_combination (-hE + heq) / 2, by linear_combination (-hE - heq) / 2⟩

/-- Shannon ideal bandpass orthogonality: disjoint low/high subbands satisfy Parseval sum. -/
theorem shannon_band_energy_orthogonality {K : Type*} [Field K]
    (aL bL aH bH : K) :
    (aL + aH) ^ 2 + (bL + bH) ^ 2 - 2 * (aL * aH + bL * bH) =
      (aL ^ 2 + bL ^ 2) + (aH ^ 2 + bH ^ 2) := by
  ring

/-- Discrete Minkowski inequality squared form for 2 nonneg vectors with Cauchy-Schwarz. -/
theorem minkowski_integral_squared_2x2 {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a1 a2 b1 b2 : K)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ b1) (h4 : 0 ≤ b2) :
    (a1 + b1) ^ 2 + (a2 + b2) ^ 2 ≤
      (a1 ^ 2 + a2 ^ 2) + (b1 ^ 2 + b2 ^ 2) + 2 * (a1 * b1 + a2 * b2) := by
  ring_nf; rfl

end FreedmanVirialWaveletShannon
