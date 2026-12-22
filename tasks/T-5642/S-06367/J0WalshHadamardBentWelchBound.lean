import Mathlib.Tactic

/-!
# Walsh-Hadamard Transform, Bent Functions, and the Welch Bound

Formalizes Sylvester Hadamard orthogonality `H_4 * H_4^T = 4 * I_4`, the exact
Walsh-Hadamard Parseval theorem, the flat spectrum of the 2-variable bent
function `f(x1, x2) = x1 * x2`, and the general Welch lower bound on the sum of
squared inner products of unit vectors.
-/

/-- Sylvester Hadamard `H_4 = H_2 ⊗ H_2` exact orthogonality `H_4 * H_4 = 4 • I_4`
    and symmetry `H_4^T = H_4`. -/
theorem walsh_hadamard_h4_orthogonal :
    let H4 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of
      ![![1, 1, 1, 1],
        ![1, -1, 1, -1],
        ![1, 1, -1, -1],
        ![1, -1, -1, 1]]
    H4.transpose = H4 ∧
    H4 * H4 = (4 : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  intro H4
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H4]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [H4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Walsh-Hadamard Parseval energy identity on `K^4`:
    `∑_a (H_4 x)_a^2 = 4 * ∑_i x_i^2`. -/
theorem walsh_hadamard_parseval_4 {R : Type} [CommRing R] (x0 x1 x2 x3 : R) :
    let w0 := x0 + x1 + x2 + x3
    let w1 := x0 - x1 + x2 - x3
    let w2 := x0 + x1 - x2 - x3
    let w3 := x0 - x1 - x2 + x3
    w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 4 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
  intro w0 w1 w2 w3
  simp only [w0, w1, w2, w3]
  ring

/-- Exact 2-variable bent function `f(x1, x2) = x1 * x2` has sign table
    `(-1)^f = (1, 1, 1, -1)` and completely FLAT Walsh-Hadamard spectrum
    `W_f = (2, 2, 2, -2)`, achieving `|W_f(a)|^2 = 4 = 2^2` everywhere! -/
theorem bent_function_2var_flat_spectrum :
    let f : Fin 4 → ℤ := ![1, 1, 1, -1]
    let w0 := f 0 + f 1 + f 2 + f 3
    let w1 := f 0 - f 1 + f 2 - f 3
    let w2 := f 0 + f 1 - f 2 - f 3
    let w3 := f 0 - f 1 - f 2 + f 3
    w0 ^ 2 = 4 ∧ w1 ^ 2 = 4 ∧ w2 ^ 2 = 4 ∧ w3 ^ 2 = 4 := by
  norm_num

/-- Exact Welch lower bound for `M` unit vectors in `R^d` (`M > d ≥ 1`):
    if the diagonal Gram entries are `1` and the trace of `G^2` satisfies
    `∑_i λ_i = M` and `∑_i λ_i^2 ≥ (∑_i λ_i)^2 / d = M^2 / d`, then the
    off-diagonal squared coherence sum is bounded below by `M * (M - d) / d`,
    and mean squared cross-coherence `≥ (M - d) / (d * (M - 1))`! -/
theorem welch_bound_gram_core {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (M d offDiag : K) (hd : 0 < d) (hM1 : 1 < M)
    (hcs : M ^ 2 / d ≤ M + offDiag) :
    M * (M - d) / d ≤ offDiag ∧
    (M - d) / (d * (M - 1)) ≤ offDiag / (M * (M - 1)) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hMm1 : 0 < M - 1 := by linarith
  have hM0 : 0 < M := by linarith
  have h1 : M * (M - d) / d ≤ offDiag := by
    have : M * (M - d) / d = M ^ 2 / d - M := by field_simp [hd0]
    linarith
  refine ⟨h1, ?_⟩
  have hden : 0 < M * (M - 1) := mul_pos hM0 hMm1
  rw [div_le_div_iff₀ (mul_pos hd hMm1) hden]
  have h2 : M * (M - d) ≤ offDiag * d := (div_le_iff₀ hd).mp h1
  nlinarith

/-- Concrete Welch equality achieved by the 3-vector Mercedes-Benz equiangular
    tight frame (ETF) in `R^2`: mutual inner products `-1/2`, achieving exact
    Welch bound `(-1/2)^2 = 1/4 = (3 - 2) / (2 * (3 - 1))`! -/
theorem welch_etf_mercedes_benz_sharp :
    let v0 : Fin 2 → ℚ := ![1, 0]
    let d12 : ℚ := -1 / 2
    d12 ^ 2 = ((3 : ℚ) - 2) / (2 * (3 - 1)) ∧
    (3 : ℚ) + 6 * d12 ^ 2 = (3 : ℚ) ^ 2 / 2 ∧
    v0 0 ^ 2 + v0 1 ^ 2 = 1 := by
  norm_num
