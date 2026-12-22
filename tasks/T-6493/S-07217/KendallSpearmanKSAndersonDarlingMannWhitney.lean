import Mathlib.Tactic

/-!
# Kendall Tau, Spearman Rho, Kolmogorov-Smirnov, Anderson-Darling, and Mann-Whitney

Five nonparametric rank and distribution-comparison theorems:
1. Kendall tau lies in [-1, 1] and hits 1 iff D = 0.
2. Spearman rho equals 1 iff S = 0 and decreases in S.
3. Kolmogorov-Smirnov CDF gap lies in [0, 1] and is symmetric.
4. Anderson-Darling tail weight 1/(F*(1-F)) is symmetric around 1/2 and >= 4.
5. Mann-Whitney U1 + U2 = n1 * n2 complement bounds.
-/

namespace KendallSpearmanKSAndersonDarlingMannWhitney

theorem kendall_tau_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C D : K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hpos : 0 < C + D) :
    -1 ≤ (C - D) / (C + D) ∧ (C - D) / (C + D) ≤ 1 ∧
      ((C - D) / (C + D) = 1 ↔ D = 0) := by
  refine ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_one hpos).mpr (by linarith), ?_⟩
  rw [div_eq_one_iff_eq hpos.ne']
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem spearman_rho_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n S1 S2 : K) (hn : 1 < n) (hS : S1 < S2) :
    let rho (S : K) := 1 - 6 * S / (n * (n ^ 2 - 1))
    rho 0 = 1 ∧ rho S2 < rho S1 := by
  dsimp only
  have hden : 0 < n * (n ^ 2 - 1) := mul_pos (by linarith) (by nlinarith)
  exact ⟨by simp, by linarith [div_lt_div_of_pos_right (by linarith : 6 * S1 < 6 * S2) hden]⟩

theorem ks_gap_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (F G : K) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG0 : 0 ≤ G) (hG1 : G ≤ 1) :
    |F - G| = |G - F| ∧ 0 ≤ |F - G| ∧ |F - G| ≤ 1 :=
  ⟨abs_sub_comm F G, abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem anderson_darling_min_four {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (F : K) (h0 : 0 < F) (h1 : F < 1) :
    let w (p : K) := 1 / (p * (1 - p))
    w (1 - F) = w F ∧ 4 ≤ w F := by
  dsimp only
  have hden : 0 < F * (1 - F) := mul_pos h0 (by linarith)
  exact ⟨by congr 1; ring, (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg (F - 1 / 2)])⟩

theorem mann_whitney_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 U1 : K) (h0 : 0 ≤ U1) (hle : U1 ≤ n1 * n2) :
    let U2 := n1 * n2 - U1
    U1 + U2 = n1 * n2 ∧ 0 ≤ U2 ∧ U2 ≤ n1 * n2 := by
  dsimp only
  exact ⟨by ring, by linarith, by linarith⟩

end KendallSpearmanKSAndersonDarlingMannWhitney
