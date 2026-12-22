import Mathlib.Tactic

/-!
# Ring-LWE Negacyclic Order, Fleiss Kappa, ICC, ROC AUC, and NDCG

Five lattice-cryptography, inter-rater-reliability, and ranking-metric theorems:
1. Ring-LWE / negacyclic quotient X^4 + 1 = 0 implies X^8 = 1 and X^5 = -X.
2. Fleiss kappa perfect-agreement and chance-agreement values.
3. Intraclass correlation ICC = varB / (varB + varW) stays in [0, 1].
4. ROC AUC flip involution and [0, 1] invariance.
5. NDCG unit-interval bounds and equality iff DCG = IDCG.
-/

namespace RingLWEBlakleyFleissICCROC

/-- Negacyclic Ring-LWE relation x^4 + 1 = 0 implies x^8 = 1 and x^5 = -x. -/
theorem ring_lwe_order_eight {R : Type*} [CommRing R] (x : R) (hx : x ^ 4 + 1 = 0) :
    x ^ 8 = 1 ∧ x ^ 5 = -x ∧ x ^ 4 = -1 := by
  have hx4 : x ^ 4 = -1 := by linear_combination hx
  refine ⟨?_, ?_, hx4⟩
  · calc x ^ 8 = (x ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hx4]
      _ = 1 := by ring
  · calc x ^ 5 = x ^ 4 * x := by ring
      _ = -1 * x := by rw [hx4]
      _ = -x := by ring

/-- Fleiss kappa returns 1 for perfect agreement and 0 for chance agreement. -/
theorem fleiss_kappa_values {K : Type*} [Field K] (pbar pebar : K) (hd : 1 - pebar ≠ 0) :
    (pbar = 1 → (pbar - pebar) / (1 - pebar) = 1) ∧
    (pbar = pebar → (pbar - pebar) / (1 - pebar) = 0) :=
  ⟨fun h => by rw [h, div_self hd], fun h => by rw [h, sub_self, zero_div]⟩

/-- Intraclass correlation coefficient ICC sits in [0, 1]. -/
theorem icc_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (vB vW : K) (hB : 0 ≤ vB) (hW : 0 ≤ vW) (hp : 0 < vB + vW) :
    0 ≤ vB / (vB + vW) ∧ vB / (vB + vW) ≤ 1 :=
  ⟨div_nonneg hB hp.le, (div_le_one hp).mpr (by linarith)⟩

/-- ROC AUC score-flip map is an involution preserving [0, 1]. -/
theorem roc_auc_involution {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (auc : K) (h0 : 0 ≤ auc) (h1 : auc ≤ 1) :
    1 - (1 - auc) = auc ∧ 0 ≤ 1 - auc ∧ 1 - auc ≤ 1 :=
  ⟨by ring, by linarith, by linarith⟩

/-- NDCG lies in [0, 1] and equals 1 iff DCG = IDCG. -/
theorem ndcg_unit_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (dcg idcg : K) (hd0 : 0 ≤ dcg) (hle : dcg ≤ idcg) (hi : 0 < idcg) :
    0 ≤ dcg / idcg ∧ dcg / idcg ≤ 1 ∧ (dcg / idcg = 1 ↔ dcg = idcg) :=
  ⟨div_nonneg hd0 hi.le, (div_le_one hi).mpr hle, div_eq_one_iff_eq hi.ne'⟩

end RingLWEBlakleyFleissICCROC
