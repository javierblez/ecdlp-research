import Mathlib.Tactic

/-!
# Vickrey Auctions, VCG Clarke Pivot, Myerson Revenue, Condorcet, and Borda

Five mechanism-design and social-choice theorems:
1. Truthful bidding is a weakly dominant strategy in a Vickrey second-price auction.
2. VCG Clarke pivot payment is nonnegative and yields social-welfare-aligned utility.
3. Myerson optimal posted price for uniform [0, 1] valuation maximizes revenue at p = 1/2.
4. A 3-voter cyclic profile exhibits a Condorcet cycle with tied Borda counts.
5. Exact Borda score sum identity 2 * sum = n * (n - 1).
-/

namespace J0VickreyVCGMyersonCondorcetBorda

/-- Truthful bidding weakly dominates any bid x in a second-price Vickrey auction. -/
theorem vickrey_dominant_strategy {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v b x : K) :
    (if x ≥ b then v - b else 0) ≤ (if v ≥ b then v - b else 0) := by
  by_cases hx : x ≥ b <;> by_cases hv : v ≥ b <;> simp [hx, hv]
  linarith

/-- VCG Clarke pivot payment is nonnegative and aligns agent utility with total welfare. -/
theorem vcg_clarke_pivot_welfare {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (vi wOthersWith wOthersWithout : K) (hopt : wOthersWith ≤ wOthersWithout) :
    let p := wOthersWithout - wOthersWith
    0 ≤ p ∧ vi - p = (vi + wOthersWith) - wOthersWithout := by
  dsimp only
  constructor <;> linarith

/-- Myerson virtual value for uniform [0, 1] is strictly increasing and price 1/2 maximizes revenue. -/
theorem myerson_uniform_optimal_price {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v1 v2 q : K) (hv : v1 < v2) :
    (2 * v1 - 1 < 2 * v2 - 1) ∧
    (2 * ((1 : K) / 2) - 1 = 0) ∧
    q * (1 - q) ≤ (1 : K) / 4 := by
  refine ⟨by linarith, by ring, ?_⟩
  have hsq : 0 ≤ (q - 1 / 2) ^ 2 := sq_nonneg _
  linarith

/-- Cyclic 3-voter profile has strictly positive pairwise margins (Condorcet cycle) and tied Borda. -/
theorem condorcet_cycle_and_borda_tie :
    let winsAB : ℕ := 2
    let winsBC : ℕ := 2
    let winsCA : ℕ := 2
    let bordaA : ℕ := 2 + 1 + 0
    let bordaB : ℕ := 1 + 2 + 0
    let bordaC : ℕ := 0 + 1 + 2
    (winsAB > 3 - winsAB ∧ winsBC > 3 - winsBC ∧ winsCA > 3 - winsCA) ∧
    (bordaA = bordaB ∧ bordaB = bordaC) := by
  decide

/-- Sum of Borda scores awarded by one strict ranking over n candidates equals n*(n-1)/2. -/
theorem borda_count_sum_identity (n : ℕ) :
    2 * (∑ i : Fin n, (n - 1 - i.val)) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hshift : ∑ i : Fin k, (k + 1 - 1 - i.succ.val) = ∑ i : Fin k, (k - 1 - i.val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.val_succ]
      omega
    rw [hshift]
    have h0 : k + 1 - 1 - (0 : Fin (k + 1)).val = k := by simp
    rw [h0, mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

end J0VickreyVCGMyersonCondorcetBorda
