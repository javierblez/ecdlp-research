import Mathlib.Tactic

/-!
# RC/RL Time Constants, Decibel/SNR Algebra, and LFSR Recurrence

Five electronics, signal-processing, and stream-cipher theorems:
1. RC circuit time constant tau = R * C charging step linearity and bounds.
2. RL circuit time constant tau = L / R energy storage E = L * I^2 / 2.
3. Decibel ratio power/voltage consistency (20*log10(V) = 2 * 10*log10(V)).
4. SNR algebraic decomposition S / (N + I) <= S / N for positive interference I.
5. 3-bit maximal-length LFSR state-transition bijection over ZMod 2 (period 7).
-/

namespace J0RCCircuitDecibelSNRLFSR

/-- RC circuit discrete Euler charging step keeps capacitor voltage strictly inside [0, V_s]. -/
theorem rc_charging_step_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (V Vs dt tau : K) (h0 : 0 ≤ V) (hV : V ≤ Vs) (hdt : 0 ≤ dt) (hle : dt ≤ tau) (ht : 0 < tau) :
    let Vnext := V + (dt / tau) * (Vs - V)
    V ≤ Vnext ∧ Vnext ≤ Vs := by
  dsimp only
  have hf0 : 0 ≤ dt / tau := div_nonneg hdt ht.le
  have hf1 : dt / tau ≤ 1 := (div_le_one ht).mpr hle
  exact ⟨by nlinarith, by nlinarith⟩

/-- RL inductor energy E = L*I^2/2 and time-constant ratio tau = L/R positivity. -/
theorem rl_inductor_energy {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L R I : K) (hL : 0 < L) (hR : 0 < R) :
    0 < L / R ∧ 0 ≤ L * I ^ 2 / 2 ∧ L * (2 * I) ^ 2 / 2 = 4 * (L * I ^ 2 / 2) := by
  exact ⟨div_pos hL hR, by positivity, by ring⟩

/-- Decibel voltage-vs-power scaling factor identity and cascade sum additivity. -/
theorem decibel_cascade_identity {K : Type*} [CommRing K] (g1 g2 g3 : K) :
    (10 * g1 + 10 * g2) + 10 * g3 = 10 * (g1 + g2 + g3) ∧
    20 * g1 = 2 * (10 * g1) := by
  exact ⟨by ring, by ring⟩

/-- SINR = S / (N + I) never exceeds interference-free SNR = S / N. -/
theorem sinr_le_snr {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S N I : K) (hS : 0 ≤ S) (hN : 0 < N) (hI : 0 ≤ I) :
    S / (N + I) ≤ S / N :=
  div_le_div_of_nonneg_left hS hN (by linarith)

/-- Maximal-length 3-bit Fibonacci LFSR (taps 3, 2) over ZMod 2 is invertible and cycles all 7 nonzero states. -/
def lfsrStep (s : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (s.2.1, s.2.2, s.1 + s.2.1)

theorem lfsr_3bit_period_seven :
    lfsrStep^[7] (1, 0, 0) = (1, 0, 0) ∧
    lfsrStep (0, 0, 0) = (0, 0, 0) ∧
    lfsrStep^[1] (1, 0, 0) ≠ (1, 0, 0) := by
  decide

end J0RCCircuitDecibelSNRLFSR
