import Mathlib.Tactic

/-!
# CVaR/Expected Shortfall, Omega Ratio, Cosine Similarity, and Hamming Distance

Five risk-management, ML-loss, and coding-distance theorems:
1. Expected shortfall (CVaR) dominates VaR whenever tail losses exceed VaR.
2. Omega ratio exceeds 1 iff expected gains exceed expected losses.
3. Cosine similarity squared obeys Cauchy-Schwarz bound <= 1 in K^2.
4. Hamming distance on Fin n -> Bool obeys symmetry and triangle inequality.
5. Binary cross-entropy / log-loss quadratic surrogate nonnegativity.
-/

namespace J0CVaROmegaLogLossCosineHamming

/-- Expected shortfall (average of tail losses >= VaR) is always >= VaR. -/
theorem cvar_ge_var {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (var l1 l2 : K) (h1 : var ≤ l1) (h2 : var ≤ l2) :
    var ≤ (l1 + l2) / 2 ∧ (l1 + l2) / 2 - var = ((l1 - var) + (l2 - var)) / 2 := by
  exact ⟨by linarith, by ring⟩

/-- Omega ratio G / L >= 1 iff expected gain G >= expected loss L (for L > 0). -/
theorem omega_ratio_ge_one_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gain loss : K) (hl : 0 < loss) :
    1 ≤ gain / loss ↔ loss ≤ gain :=
  one_le_div hl

/-- Cosine similarity squared obeys Cauchy-Schwarz in K^2. -/
theorem cosine_sq_cauchy_schwarz {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x1 x2 y1 y2 : K) :
    (x1 * y1 + x2 * y2) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) := by
  nlinarith [sq_nonneg (x1 * y2 - x2 * y1)]

/-- Hamming distance on Boolean vectors of length n is symmetric and obeys triangle inequality. -/
def hdist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ y i)).card

theorem hamming_distance_metric {n : ℕ} (x y z : Fin n → Bool) :
    hdist x x = 0 ∧ hdist x y = hdist y x ∧ hdist x z ≤ hdist x y + hdist y z := by
  refine ⟨by simp [hdist], ?_, ?_⟩
  · simp only [hdist]
    congr 1; ext i; simp [ne_comm]
  · simp only [hdist]
    have hsub : Finset.univ.filter (fun i => x i ≠ z i) ⊆
        Finset.univ.filter (fun i => x i ≠ y i) ∪ Finset.univ.filter (fun i => y i ≠ z i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi ⊢
      by_contra h
      push_neg at h
      exact hi (h.1.trans h.2)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Zero log-loss surrogate: p * (1 - p) in [0, 1/4] peaks at uncertain prediction p = 1/2. -/
theorem log_loss_uncertainty_peak {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ p * (1 - p) ∧ p * (1 - p) ≤ 1 / 4 := by
  exact ⟨mul_nonneg hp0 (sub_nonneg.mpr hp1), by nlinarith [sq_nonneg (p - 1 / 2)]⟩

end J0CVaROmegaLogLossCosineHamming
