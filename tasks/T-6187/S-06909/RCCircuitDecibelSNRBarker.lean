import Mathlib.Tactic

/-!
# RC/RL Circuits, Decibels, SINR, and De Bruijn/Barker Sequence Properties

Five electronics, communications, and sequence-design theorems:
1. RC charging Euler step stays inside [V, Vs].
2. RL inductor energy scaling and time constant positivity.
3. Decibel cascade additivity and 20*g = 2*(10*g) equivalence.
4. SINR <= SNR inequality under nonnegative interference.
5. Barker-3 code [1, 1, -1] out-of-phase autocorrelation bounded by 1.
-/

namespace RCCircuitDecibelSNRBarker

/-- RC Euler charging step keeps capacitor voltage in [V, Vs]. -/
theorem rc_step_invariant {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (V Vs dt tau : K) (hV : V ≤ Vs) (hdt : 0 ≤ dt) (hle : dt ≤ tau) (ht : 0 < tau) :
    V ≤ V + (dt / tau) * (Vs - V) ∧ V + (dt / tau) * (Vs - V) ≤ Vs := by
  have hf0 : 0 ≤ dt / tau := div_nonneg hdt ht.le
  have hf1 : dt / tau ≤ 1 := (div_le_one ht).mpr hle
  exact ⟨by nlinarith, by nlinarith⟩

/-- RL inductor energy E = L*I^2/2 quadruples when current doubles. -/
theorem rl_energy_scaling {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L R I : K) (hL : 0 < L) (hR : 0 < R) :
    0 < L / R ∧ 0 ≤ L * I ^ 2 / 2 ∧ L * (2 * I) ^ 2 / 2 = 4 * (L * I ^ 2 / 2) :=
  ⟨div_pos hL hR, by positivity, by ring⟩

/-- Decibel cascade gain additivity across three linear stages. -/
theorem decibel_stage_sum {K : Type*} [CommRing K] (g1 g2 g3 : K) :
    (10 * g1 + 10 * g2) + 10 * g3 = 10 * (g1 + g2 + g3) ∧ 20 * g1 = 2 * (10 * g1) :=
  ⟨by ring, by ring⟩

/-- SINR = S / (N + I) never exceeds SNR = S / N. -/
theorem sinr_bounded_by_snr {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S N I : K) (hS : 0 ≤ S) (hN : 0 < N) (hI : 0 ≤ I) :
    S / (N + I) ≤ S / N :=
  div_le_div_of_nonneg_left hS hN (by linarith)

/-- Barker length-3 sequence [1, 1, -1] has peak 3 and all sidelobes bounded by 1. -/
theorem barker_3_autocorr :
    let b : Fin 3 → ℤ := ![1, 1, -1]
    b 0 * b 0 + b 1 * b 1 + b 2 * b 2 = 3 ∧
    |b 0 * b 1 + b 1 * b 2| ≤ 1 ∧
    |b 0 * b 2| ≤ 1 := by
  decide

end RCCircuitDecibelSNRBarker
