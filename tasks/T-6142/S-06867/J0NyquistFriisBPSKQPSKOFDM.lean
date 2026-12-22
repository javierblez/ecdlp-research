import Mathlib.Tactic

/-!
# Nyquist Rate, Friis Transmission, BPSK/QPSK Energy, and OFDM Orthogonality

Five digital-communications and RF-engineering theorems:
1. Nyquist-Shannon sampling rate strict inequality f_s >= 2*B prevents aliasing.
2. Friis free-space path-loss inverse-square scaling: doubling distance drops power 4x.
3. BPSK antipodal constellation Euclidean distance squared d^2 = 4 * E_b.
4. QPSK 4-point constellation constant envelope and minimum distance squared 2 * E_s.
5. Discrete OFDM 4-subcarrier DFT basis orthogonality over CommRing / fourth root of unity.
-/

namespace J0NyquistFriisBPSKQPSKOFDM

/-- Nyquist sampling criterion f_s >= 2*B guarantees positive guard margin f_s - B >= B. -/
theorem nyquist_rate_guard_band {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs B : K) (hB : 0 ≤ B) (hnyq : 2 * B ≤ fs) :
    B ≤ fs - B ∧ fs / 2 ≥ B := by
  exact ⟨by linarith, by linarith⟩

/-- Friis free-space transmission equation drops received power by 4x when distance doubles. -/
theorem friis_inverse_square_law {K : Type*} [Field K] [CharZero K]
    (Pt Gt Gr lam d : K) (hd : d ≠ 0) :
    let Pr (R : K) := Pt * Gt * Gr * (lam / (4 * R)) ^ 2
    Pr (2 * d) = Pr d / 4 := by
  dsimp only
  field_simp [hd]
  ring

/-- BPSK antipodal symbols (+a, -a) have energy a^2 and squared distance 4*a^2. -/
theorem bpsk_antipodal_distance {K : Type*} [CommRing K] (a : K) :
    (a - (-a)) ^ 2 = 4 * a ^ 2 ∧ (-a) ^ 2 = a ^ 2 := by
  exact ⟨by ring, by ring⟩

/-- QPSK Gray-labeled symbols (+-a, +-a) have constant energy 2*a^2 and min dist^2 = 4*a^2. -/
theorem qpsk_constellation_geometry {K : Type*} [CommRing K] (a : K) :
    (a ^ 2 + a ^ 2 = 2 * a ^ 2) ∧
    ((-a) ^ 2 + a ^ 2 = 2 * a ^ 2) ∧
    ((a - (-a)) ^ 2 + (a - a) ^ 2 = 2 * (2 * a ^ 2)) ∧
    ((a - (-a)) ^ 2 + (a - (-a)) ^ 2 = 4 * (2 * a ^ 2)) := by
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- OFDM 4-subcarrier orthogonality: sum_{n=0}^3 w^n = 0 for any primitive 4th root w^2 = -1. -/
theorem ofdm_4_subcarrier_orthogonal {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 = -1) :
    1 + w + w ^ 2 + w ^ 3 = 0 ∧ w ^ 4 = 1 := by
  refine ⟨?_, ?_⟩
  · calc 1 + w + w ^ 2 + w ^ 3 = (1 + w) * (1 + w ^ 2) := by ring
      _ = (1 + w) * (1 + -1) := by rw [hw]
      _ = 0 := by ring
  · calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hw]
      _ = 1 := by ring

end J0NyquistFriisBPSKQPSKOFDM
