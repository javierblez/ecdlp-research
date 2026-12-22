import Mathlib.Tactic

/-!
# Nyquist Rate, Friis Transmission, BPSK/QPSK, and OFDM Orthogonality

Five digital-communications and RF-engineering theorems:
1. Nyquist sampling rate guard band f_s >= 2*B.
2. Friis free-space path-loss quartering when distance doubles.
3. BPSK antipodal energy and squared Euclidean distance.
4. QPSK constant-envelope geometry and minimum distance.
5. OFDM 4-subcarrier primitive-root orthogonality sum = 0.
-/

namespace NyquistFriisBPSKQPSKOFDM

/-- Nyquist criterion f_s >= 2*B guarantees f_s - B >= B and f_s / 2 >= B. -/
theorem nyquist_guard_margin {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs B : K) (hnyq : 2 * B ≤ fs) :
    B ≤ fs - B ∧ B ≤ fs / 2 :=
  ⟨by linarith, by linarith⟩

/-- Friis inverse-square law drops received power by factor 4 when distance doubles. -/
theorem friis_quarter_power {K : Type*} [Field K] [CharZero K]
    (Pt Gt Gr lam d : K) (hd : d ≠ 0) :
    Pt * Gt * Gr * (lam / (4 * (2 * d))) ^ 2 = (Pt * Gt * Gr * (lam / (4 * d)) ^ 2) / 4 := by
  field_simp [hd]
  ring

/-- BPSK antipodal distance squared equals 4*a^2. -/
theorem bpsk_distance_sq {K : Type*} [CommRing K] (a : K) :
    (a - (-a)) ^ 2 = 4 * a ^ 2 ∧ (-a) ^ 2 = a ^ 2 :=
  ⟨by ring, by ring⟩

/-- QPSK constant-envelope energy 2*a^2 and adjacent/diagonal squared distances. -/
theorem qpsk_constellation_distances {K : Type*} [CommRing K] (a : K) :
    a ^ 2 + a ^ 2 = 2 * a ^ 2 ∧
    (a - (-a)) ^ 2 + (a - a) ^ 2 = 2 * (2 * a ^ 2) ∧
    (a - (-a)) ^ 2 + (a - (-a)) ^ 2 = 4 * (2 * a ^ 2) :=
  ⟨by ring, by ring, by ring⟩

/-- OFDM 4-subcarrier DFT sum vanishes for any element satisfying w^2 = -1. -/
theorem ofdm_subcarrier_sum_zero {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 = -1) :
    1 + w + w ^ 2 + w ^ 3 = 0 ∧ w ^ 4 = 1 := by
  refine ⟨?_, ?_⟩
  · calc 1 + w + w ^ 2 + w ^ 3 = (1 + w) * (1 + w ^ 2) := by ring
      _ = (1 + w) * (1 + -1) := by rw [hw]
      _ = 0 := by ring
  · calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hw]
      _ = 1 := by ring

end NyquistFriisBPSKQPSKOFDM
