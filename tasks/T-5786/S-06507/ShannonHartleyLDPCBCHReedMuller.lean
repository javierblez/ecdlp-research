import Mathlib.Tactic

/-!
# Shannon-Hartley, Reed-Muller, LDPC Tanner Rate, BCH Packing, and MDS Erasure

Formalizes exact theorems in channel coding and communications: the
Shannon-Hartley bandwidth-SNR monotonicity, Reed-Muller `RM(1, m)` Plotkin
optimality, Gallager LDPC `(dv, dc)`-regular Tanner-graph design rate,
binary BCH `[15, 7, 5]` and `[15, 5, 7]` sphere-packing bounds, and MDS erasure
matrix invertibility over `ZMod 5`.
-/

/-- Shannon-Hartley spectral-efficiency rational surrogate monotonicity:
    `B * (S / (N0 * B + S)) = S / (N0 + S / B)` increases monotonically toward
    the power-limited limit `S / N0` as bandwidth `B` grows (`B1 ≤ B2`)! -/
theorem shannon_hartley_bandwidth_limit {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (S N0 B1 B2 : K)
    (hS : 0 < S) (hN : 0 < N0) (hB1 : 0 < B1) (h12 : B1 ≤ B2) :
    let cap (B : K) := S / (N0 + S / B)
    cap B1 ≤ cap B2 ∧ cap B2 < S / N0 := by
  intro cap
  have hB2 : 0 < B2 := lt_of_lt_of_le hB1 h12
  have hd1 : 0 < N0 + S / B1 := by positivity
  have hd2 : 0 < N0 + S / B2 := by positivity
  constructor
  · exact div_le_div_of_nonneg_left (le_of_lt hS) hd2
      (by linarith [div_le_div_of_nonneg_left (le_of_lt hS) hB1 h12])
  · exact div_lt_div_of_pos_left hS hN (by linarith [div_pos hS hB2])

/-- Reed-Muller first-order code `RM(1, m)` (`n = 2^m`, `k = m + 1`, `d = 2^(m-1)`):
    for all `m ≥ 1`, achieves exact Plotkin boundary `2 * d = n` and satisfies
    the Singleton bound `k + d ≤ n + 1`! -/
theorem reed_muller_rm1_parameters (m : ℕ) (hm : 1 ≤ m) :
    let n := 2 ^ m
    let k := m + 1
    let d := 2 ^ (m - 1)
    2 * d = n ∧ k + d ≤ n + 1 := by
  intro n k d
  have h2d : 2 * d = n := by
    simp only [d, n]
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  refine ⟨h2d, ?_⟩
  have hlin : m ≤ 2 ^ (m - 1) := by
    induction m with
    | zero => omega
    | succ r ih =>
      rcases r with _ | r'
      · norm_num
      · have hr := ih (by omega)
        simp only [Nat.add_sub_cancel] at hr ⊢
        rw [pow_succ']
        omega
  omega

/-- Gallager `(dv, dc)`-regular LDPC Tanner-graph design rate:
    double-counting edges `n * dv = m * dc` (`n, dc > 0`, `0 < dv < dc`) yields
    exact rate `R = 1 - m / n = 1 - dv / dc ∈ (0, 1)`! -/
theorem ldpc_tanner_graph_rate {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n m dv dc : K)
    (hn : 0 < n) (hdc : 0 < dc) (hdv0 : 0 < dv) (hlt : dv < dc)
    (hedge : n * dv = m * dc) :
    1 - m / n = 1 - dv / dc ∧ 0 < 1 - dv / dc ∧ 1 - dv / dc < 1 := by
  have hratio : m / n = dv / dc := by
    rw [div_eq_div_iff (ne_of_gt hn) (ne_of_gt hdc)]
    linarith
  rw [hratio]
  exact ⟨rfl, by rw [sub_pos, div_lt_one hdc]; exact hlt,
    by linarith [div_pos hdv0 hdc]⟩

/-- Binary BCH `[15, 7, 5]` (`t = 2`) and `[15, 5, 7]` (`t = 3`) Hamming
    sphere-packing bounds verified with exact binomial sums. -/
theorem bch_15_sphere_packing_bounds :
    2 ^ 7 * (Nat.choose 15 0 + Nat.choose 15 1 + Nat.choose 15 2) ≤ 2 ^ 15 ∧
    2 ^ 5 * (Nat.choose 15 0 + Nat.choose 15 1 + Nat.choose 15 2 + Nat.choose 15 3) ≤ 2 ^ 15 := by
  norm_num [Nat.choose]

/-- Cauchy MDS erasure-recovery `2x2` invertibility over `ZMod 5`:
    `C = [[1, 1], [1, 2]]` has `det = 1` and exact inverse `[[2, 4], [4, 1]]`! -/
theorem mds_cauchy_erasure_zmod5 :
    let C : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, 1], ![1, 2]]
    let Cinv : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![2, 4], ![4, 1]]
    C.det = 1 ∧ C * Cinv = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  intro C Cinv
  refine ⟨by rw [Matrix.det_fin_two]; simp [C]; decide, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [C, Cinv, Matrix.mul_apply, Fin.sum_univ_two] <;> decide
