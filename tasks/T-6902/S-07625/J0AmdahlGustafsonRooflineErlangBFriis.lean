import Mathlib.Tactic

/-!
# Amdahl Law, Gustafson Law, Roofline Model, Erlang B, and Friis Formula

Five computer-architecture, queueing, and RF-link theorems:
1. Amdahl speedup 1 / ((1 - p) + p / N) is strictly bounded above by 1 / (1 - p) for p < 1.
2. Gustafson scaled speedup N - (1 - p) * (N - 1) = 1 + p * (N - 1) grows linearly in N.
3. Roofline model min(P_peak, I * B) is bounded by both peak compute and memory bandwidth.
4. Erlang B blocking recurrence B(k) = (a * B_prev) / (k + a * B_prev) stays in [0, 1].
5. Friis cascade noise factor F1 + (F2 - 1) / G1 shrinks monotonically as first-stage gain G1 grows.
-/

namespace J0AmdahlGustafsonRooflineErlangBFriis

/-- Amdahl law speedup never exceeds serial limit 1 / (1 - p) for parallel fraction p in [0, 1). -/
theorem amdahl_speedup_cap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p N : K) (hp0 : 0 ≤ p) (hp1 : p < 1) (hN : 1 ≤ N) :
    let S := 1 / ((1 - p) + p / N)
    1 ≤ S ∧ S ≤ 1 / (1 - p) := by
  dsimp only
  have hs : 0 < 1 - p := by linarith
  have hNp : 0 < N := by linarith
  have hpN_nn : 0 ≤ p / N := div_nonneg hp0 hNp.le
  have hpN_le : p / N ≤ p := (div_le_iff₀ hNp).mpr (by nlinarith)
  have hden : 0 < (1 - p) + p / N := by linarith
  exact ⟨(one_le_div hden).mpr (by linarith),
    div_le_div_of_nonneg_left one_pos.le hs (by linarith)⟩

/-- Gustafson-Barsis scaled speedup equals 1 + p * (N - 1) and lies in [1, N]. -/
theorem gustafson_scaled_speedup {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (p N : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hN : 1 ≤ N) :
    let G := N - (1 - p) * (N - 1)
    G = 1 + p * (N - 1) ∧ 1 ≤ G ∧ G ≤ N := by
  dsimp only
  exact ⟨by ring, by nlinarith, by nlinarith⟩

/-- Roofline attainable performance min(peak, I * bw) is bounded by peak and I * bw. -/
theorem roofline_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (peak I bw : K) (hpeak : 0 ≤ peak) (hI : 0 ≤ I) (hbw : 0 ≤ bw) :
    0 ≤ min peak (I * bw) ∧ min peak (I * bw) ≤ peak ∧ min peak (I * bw) ≤ I * bw :=
  ⟨le_min hpeak (mul_nonneg hI hbw), min_le_left _ _, min_le_right _ _⟩

/-- Erlang B single-step recurrence (a * b) / (c + a * b) stays in [0, 1] for a, b >= 0, c > 0. -/
theorem erlang_b_step_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    0 ≤ (a * b) / (c + a * b) ∧ (a * b) / (c + a * b) ≤ 1 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hd : 0 < c + a * b := by linarith
  exact ⟨div_nonneg hab hd.le, (div_le_one hd).mpr (by linarith)⟩

/-- Friis noise factor F1 + (F2 - 1) / G1 decreases as first-stage gain G1 increases. -/
theorem friis_noise_monotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f1 f2 g1 g2 : K) (hf2 : 1 ≤ f2) (hg1 : 0 < g1) (hlt : g1 < g2) :
    f1 + (f2 - 1) / g2 ≤ f1 + (f2 - 1) / g1 := by
  have h := div_le_div_of_nonneg_left (by linarith : 0 ≤ f2 - 1) hg1 hlt.le
  linarith

end J0AmdahlGustafsonRooflineErlangBFriis
