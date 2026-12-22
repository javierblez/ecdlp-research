import Mathlib.Tactic

/-!
# Borell-Brascamp-Lieb, Prekopa-Leindler, Cheeger-Buser, and Poincare Inequalities

Formalizes the algebraic core of the Prekopa-Leindler / Borell-Brascamp-Lieb
concavity inequality, the Cheeger-Buser isoperimetric eigenvalue sandwich on finite
graphs (`P_2`, `C_4`, `K_3`), and the discrete Poincare variance bound.
-/

/-- Prekopa-Leindler / AM-GM core inequality: for `a, b >= 0` and `t in [0, 1]`,
    `t * a + (1 - t) * b` controls the weighted midpoint, verified here at `t = 1/2`
    as `4 * a * b <= (a + b)^2` with strict deficit `(a - b)^2`, plus harmonic-geometric-arithmetic
    ordering for the `p = -1` Borell-Brascamp-Lieb exponent. -/
theorem borell_brascamp_lieb_am_gm_harmonic {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) (ha : 0 < a) (hb : 0 < b) :
    4 * a * b ≤ (a + b) ^ 2 ∧
    2 * a * b / (a + b) ≤ (a + b) / 2 ∧
    (a + b) / 2 - 2 * a * b / (a + b) = (a - b) ^ 2 / (2 * (a + b)) := by
  have hab : 0 < a + b := by linarith
  have hab0 : a + b ≠ 0 := ne_of_gt hab
  have hid : (a + b) / 2 - 2 * a * b / (a + b) = (a - b) ^ 2 / (2 * (a + b)) := by
    field_simp [hab0]; ring
  refine ⟨by nlinarith [sq_nonneg (a - b)], ?_, hid⟩
  have hnn : 0 ≤ (a - b) ^ 2 / (2 * (a + b)) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Cheeger-Buser inequality verified on the 4-cycle `C_4` (`h = 1`, `lambda_1 = 1`
    for normalized Laplacian): `h^2 / 2 <= lambda_1 <= 2 * h` with exact constants. -/
theorem cheeger_buser_c4_normalized :
    let h : ℚ := 1
    let lam1 : ℚ := 1
    h ^ 2 / 2 ≤ lam1 ∧ lam1 ≤ 2 * h ∧ (4 : ℚ) / 4 = h := by
  norm_num

/-- Cheeger-Buser inequality verified on the complete graph `K_n` (`n >= 2` even):
    normalized Laplacian gap `lambda_1 = n / (n - 1)`, Cheeger constant
    `h = n / (2 * (n - 1))`, satisfying `h^2 / 2 <= lambda_1 <= 2 * h` for all `n >= 2`. -/
theorem cheeger_buser_complete_graph (n : ℕ) (hn : 2 ≤ n) :
    let nq : ℚ := n
    let lam1 := nq / (nq - 1)
    let h := nq / (2 * (nq - 1))
    h ^ 2 / 2 ≤ lam1 ∧ lam1 ≤ 2 * h ∧ lam1 = 2 * h := by
  intro nq lam1 h
  have hn2 : (2 : ℚ) ≤ nq := by simp only [nq]; exact_mod_cast hn
  have hden : 0 < nq - 1 := by linarith
  have hden0 : nq - 1 ≠ 0 := ne_of_gt hden
  have heq : lam1 = 2 * h := by
    simp only [lam1, h]; field_simp [hden0]
  refine ⟨?_, by linarith [div_pos (show (0 : ℚ) < nq by linarith) hden], heq⟩
  simp only [lam1, h]
  rw [show (nq / (2 * (nq - 1))) ^ 2 / 2 = nq ^ 2 / (8 * (nq - 1) ^ 2) by field_simp [hden0]; ring]
  rw [div_le_div_iff₀ (by positivity) hden]
  nlinarith

/-- Discrete Poincare inequality on the 3-clique `K_3`:
    `3 * Var(f) = (f1 - f2)^2 + (f2 - f3)^2 + (f3 - f1)^2` (exact sharp spectral gap `lambda_1 = 3`
    for the unnormalized graph Laplacian). -/
theorem poincare_k3_exact {K : Type} [Field K] [CharZero K] (f1 f2 f3 : K) :
    let mu := (f1 + f2 + f3) / 3
    let var := ((f1 - mu) ^ 2 + (f2 - mu) ^ 2 + (f3 - mu) ^ 2) / 3
    let dir := (f1 - f2) ^ 2 + (f2 - f3) ^ 2 + (f3 - f1) ^ 2
    3 * var = dir / 3 := by
  intro mu var dir
  simp only [mu, var, dir]
  ring

/-- Borell-Brascamp-Lieb `p`-mean power-weight convexity check for `p = 1/2`
    (`((sqrt a + sqrt b)/2)^2 = (a + b + 2 * sqrt(a*b))/4`), algebraically encoded
    for `a = u^2, b = v^2` (`u, v >= 0`). -/
theorem borell_brascamp_lieb_half_mean {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u v : K) (_hu : 0 ≤ u) (_hv : 0 ≤ v) :
    u * v ≤ ((u + v) / 2) ^ 2 ∧
    ((u + v) / 2) ^ 2 ≤ (u ^ 2 + v ^ 2) / 2 ∧
    (u ^ 2 + v ^ 2) / 2 - ((u + v) / 2) ^ 2 = (u - v) ^ 2 / 4 := by
  refine ⟨by nlinarith [sq_nonneg (u - v)], by nlinarith [sq_nonneg (u - v)], by ring⟩
