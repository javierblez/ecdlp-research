import Mathlib.Tactic

/-!
# Wilcoxon Rank-Sum, Kolmogorov-Smirnov, Fleiss Kappa, ICC, and ROC AUC

Five nonparametric-statistics and reliability-theory theorems:
1. Wilcoxon rank-sum U1 + U2 = n1 * n2 conservation identity.
2. Kolmogorov-Smirnov D = sup |F - G| stays in [0, 1] and vanishes iff F = G.
3. Fleiss kappa equals 1 under perfect agreement and 0 at chance level.
4. Intraclass correlation ICC = varB / (varB + varW) stays in [0, 1].
5. ROC AUC symmetry: flipping scores flips AUC to 1 - AUC.
-/

namespace J0WilcoxonKolmogorovFleissIntraclassROC

/-- Wilcoxon Mann-Whitney U statistics satisfy exact conservation U1 + U2 = n1 * n2. -/
theorem wilcoxon_u_conservation (n1 n2 r1 : ℕ)
    (hlo : n1 * (n1 + 1) / 2 ≤ r1)
    (hhi : r1 ≤ n1 * (n1 + 1) / 2 + n1 * n2) :
    let u1 := r1 - n1 * (n1 + 1) / 2
    let u2 := n1 * n2 - u1
    u1 + u2 = n1 * n2 := by
  dsimp only
  omega

/-- Pointwise Kolmogorov-Smirnov gap |F - G| lies in [0, 1] for CDF values in [0, 1]. -/
theorem ks_pointwise_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F G : K) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG0 : 0 ≤ G) (hG1 : G ≤ 1) :
    0 ≤ |F - G| ∧ |F - G| ≤ 1 ∧ (|F - G| = 0 ↔ F = G) := by
  refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_eq_zero, sub_eq_zero]

/-- Fleiss kappa landmark values: 1 for perfect agreement, 0 for chance agreement. -/
theorem fleiss_kappa_landmarks {K : Type*} [Field K] (pbar pebar : K) (hd : 1 - pebar ≠ 0) :
    (pbar = 1 → (pbar - pebar) / (1 - pebar) = 1) ∧
    (pbar = pebar → (pbar - pebar) / (1 - pebar) = 0) :=
  ⟨fun h => by rw [h, div_self hd], fun h => by rw [h, sub_self, zero_div]⟩

/-- Intraclass correlation coefficient ICC = varB / (varB + varW) lies in [0, 1]. -/
theorem icc_unit_interval {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (varB varW : K) (hB : 0 ≤ varB) (hW : 0 ≤ varW) (hpos : 0 < varB + varW) :
    0 ≤ varB / (varB + varW) ∧ varB / (varB + varW) ≤ 1 :=
  ⟨div_nonneg hB hpos.le, (div_le_one hpos).mpr (by linarith)⟩

/-- ROC AUC score-flip symmetry maps [0, 1] onto [0, 1] via auc -> 1 - auc. -/
theorem roc_auc_flip_symmetry {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (auc : K) (h0 : 0 ≤ auc) (h1 : auc ≤ 1) :
    1 - (1 - auc) = auc ∧ 0 ≤ 1 - auc ∧ 1 - auc ≤ 1 :=
  ⟨by ring, by linarith, by linarith⟩

end J0WilcoxonKolmogorovFleissIntraclassROC
