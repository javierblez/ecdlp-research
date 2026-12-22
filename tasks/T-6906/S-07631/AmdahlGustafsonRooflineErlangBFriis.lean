import Mathlib.Tactic

/-!
# Amdahl Law, Gustafson Law, Roofline Model, Erlang B, and Friis Formula

Five computer-architecture, queueing, and RF-link theorems:
1. Amdahl speedup serial cap.
2. Gustafson scaled speedup identity and bounds.
3. Roofline model min(peak, I * bw) bounds.
4. Erlang B recurrence step in [0, 1].
5. Friis cascade noise factor monotonicity.
-/

namespace AmdahlGustafsonRooflineErlangBFriis

theorem amdahl_cap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p N : K) (hp0 : 0 ≤ p) (hp1 : p < 1) (hN : 1 ≤ N) :
    1 ≤ 1 / ((1 - p) + p / N) ∧ 1 / ((1 - p) + p / N) ≤ 1 / (1 - p) := by
  have hNp : 0 < N := by linarith
  have hpN_nn : 0 ≤ p / N := div_nonneg hp0 hNp.le
  have hpN_le : p / N ≤ p := (div_le_iff₀ hNp).mpr (by nlinarith)
  exact ⟨(one_le_div (by linarith)).mpr (by linarith),
    div_le_div_of_nonneg_left one_pos.le (by linarith) (by linarith)⟩

theorem gustafson_speedup {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (p N : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hN : 1 ≤ N) :
    N - (1 - p) * (N - 1) = 1 + p * (N - 1) ∧
      1 ≤ N - (1 - p) * (N - 1) ∧ N - (1 - p) * (N - 1) ≤ N :=
  ⟨by ring, by nlinarith, by nlinarith⟩

theorem roofline_range {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (peak I bw : K) (hpeak : 0 ≤ peak) (hI : 0 ≤ I) (hbw : 0 ≤ bw) :
    0 ≤ min peak (I * bw) ∧ min peak (I * bw) ≤ peak ∧ min peak (I * bw) ≤ I * bw :=
  ⟨le_min hpeak (mul_nonneg hI hbw), min_le_left _ _, min_le_right _ _⟩

theorem erlang_b_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    0 ≤ (a * b) / (c + a * b) ∧ (a * b) / (c + a * b) ≤ 1 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  exact ⟨div_nonneg hab (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

theorem friis_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f1 f2 g1 g2 : K) (hf2 : 1 ≤ f2) (hg1 : 0 < g1) (hlt : g1 < g2) :
    f1 + (f2 - 1) / g2 ≤ f1 + (f2 - 1) / g1 := by
  linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ f2 - 1) hg1 hlt.le]

end AmdahlGustafsonRooflineErlangBFriis
