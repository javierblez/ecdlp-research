import Mathlib.Tactic

/-!
# Karger Min-Cut, Kruskal MST, Hungarian Dual, Booth Recoding, and Kirchhoff Tree

Five combinatorial-optimization, spectral-graph, and arithmetic theorems:
1. Karger random contraction survival probability telescoping product 2/(n*(n-1)).
2. Kruskal MST cut exchange inequality never increases spanning-tree weight.
3. Hungarian dual update preserves reduced-cost nonnegativity.
4. Booth signed-digit run-of-ones geometric sum identity.
5. Kirchhoff Matrix-Tree Laplacian determinant of K_3 (exact spanning-tree count = 3).
-/

namespace KargerMSTHungarianBoothKirchhoff

/-- Karger random contraction survival product telescopes to 2 / (n*(n-1)). -/
theorem karger_contraction_telescope {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    ∏ k ∈ Finset.range (n - 2), (((k + 1 : ℕ) : K) / ((k + 3 : ℕ) : K)) =
      2 / (((n - 1 : ℕ) : K) * (n : K)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [hstep, Finset.prod_range_succ, ih]
    rw [show (m - 2) + 1 = m - 1 by omega, show (m - 2) + 3 = m + 1 by omega,
        show m + 1 - 1 = m by omega]
    have h1 : ((m - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h1, h2, h3]

/-- Kruskal MST cut-property swap: replacing heavier edge by lighter crossing edge lowers weight. -/
theorem kruskal_cut_swap_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W eNew eOld : K) (h : eNew ≤ eOld) : W - eOld + eNew ≤ W := by
  linarith

/-- Hungarian dual adjustment preserves feasibility of all edges. -/
theorem hungarian_dual_feasible {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c u v eps : K) (heps : eps ≤ c - u - v) :
    0 ≤ c - (u + eps) - v := by
  linarith

/-- Booth recoding identity: a contiguous run of n ones equals 2^n - 1. -/
theorem booth_ones_run {K : Type*} [CommRing K] (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : K) ^ k = (2 : K) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Kirchhoff Matrix-Tree theorem on K_3: reduced Laplacian cofactor determinant equals 3. -/
theorem kirchhoff_matrix_tree_k3 :
    Matrix.det (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) = 3 := by
  rw [Matrix.det_fin_two]
  norm_num

end KargerMSTHungarianBoothKirchhoff
