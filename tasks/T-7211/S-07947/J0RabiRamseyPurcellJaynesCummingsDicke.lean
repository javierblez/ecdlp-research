import Mathlib.Tactic

/-!
# Rabi Frequency, Ramsey Fringe, Purcell Factor, Jaynes-Cummings, and Dicke Model

Five quantum-optics and cavity-QED theorems:
1. Generalized Rabi squared frequency O^2 + d^2 >= O^2, with equality iff detuning d = 0.
2. Ramsey fringe contrast factor (1 + V * c) / 2 lies in [0, 1] for |V| <= 1, |c| <= 1.
3. Purcell factor c * Q / V increases strictly with cavity quality factor Q.
4. Jaynes-Cummings dressed splitting 2 * g * r is strictly positive for g, r > 0.
5. Dicke superradiance emission N * (N + 1) / 2 exceeds independent emission N for N >= 2.
-/

namespace J0RabiRamseyPurcellJaynesCummingsDicke

/-- Generalized Rabi squared frequency O^2 + d^2 >= O^2 with equality iff detuning d = 0. -/
theorem rabi_freq_ge_resonant {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (O d : K) :
    O ^ 2 ≤ O ^ 2 + d ^ 2 ∧ (O ^ 2 + d ^ 2 = O ^ 2 ↔ d = 0) :=
  ⟨by linarith [sq_nonneg d], ⟨fun h => sq_eq_zero_iff.mp (by linarith), fun h => by simp [h]⟩⟩

/-- Ramsey fringe excitation probability (1 + V * c) / 2 lies in [0, 1] when |V|, |c| <= 1. -/
theorem ramsey_fringe_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (V c : K) (hV : |V| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ (1 + V * c) / 2 ∧ (1 + V * c) / 2 ≤ 1 := by
  have h1 : |V * c| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg V, abs_nonneg c]
  have h2 := abs_le.mp h1
  exact ⟨by linarith, by linarith⟩

/-- Purcell spontaneous emission factor c * Q / V grows strictly with quality factor Q. -/
theorem purcell_factor_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c Q1 Q2 V : K) (hc : 0 < c) (hQ : Q1 < Q2) (hV : 0 < V) :
    c * Q1 / V < c * Q2 / V :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hQ hc) hV

/-- Jaynes-Cummings vacuum Rabi splitting 2 * g * r is linear in coupling g and positive. -/
theorem jaynes_cummings_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (g1 g2 r : K) (hg : 0 < g1) (hr : 0 < r) :
    0 < 2 * g1 * r ∧ 2 * (g1 + g2) * r = 2 * g1 * r + 2 * g2 * r :=
  ⟨mul_pos (by linarith) hr, by ring⟩

/-- Dicke superradiance N * (N + 1) / 2 strictly exceeds independent emission N for N >= 2. -/
theorem dicke_superradiance_gt (N : ℕ) (hN : 2 ≤ N) :
    2 * N < N * (N + 1) := by
  nlinarith

end J0RabiRamseyPurcellJaynesCummingsDicke
