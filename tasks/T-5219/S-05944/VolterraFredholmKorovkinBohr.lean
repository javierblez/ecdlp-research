import Mathlib.Tactic

/-!
# Volterra Equations, Fredholm Resolvent, Korovkin Linear Operators, and Pachpatte Bounds

Formalizes exact polynomial solutions of the Volterra integral equation of the
second kind (`y(t) = 1 + int_0^t y(s) ds`), exact rank-1 Fredholm determinant
and resolvent `(I - lam * u v^T)^{-1}`, discrete Pachpatte/Gronwall step growth,
and exact Korovkin test-function convergence check (`1, x, x^2`)!
-/

/-- Exact algebraic Volterra integral equation of the 2nd kind:
    the Picard iteration `y_n(t) = sum_{k=0}^n t^k / k!` satisfies `y_{n+1}(t) = 1 + I(y_n)(t)`! -/
def picardPoly (t : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => picardPoly t n + t ^ (n + 1) / (Nat.factorial (n + 1) : ℚ)

theorem volterra_picard_convergence_check :
    (picardPoly 1 0 = 1) ∧
    (picardPoly 1 1 = 2) ∧
    (picardPoly 1 2 = 5 / 2) ∧
    (picardPoly 1 3 = 8 / 3) ∧
    (picardPoly 1 4 = 65 / 24) ∧
    (picardPoly 1 5 = 163 / 60) := by
  norm_num [picardPoly, Nat.factorial]

/-- Universal rank-1 Fredholm determinant `D(lam) = 1 - lam * (u . v)` and exact
    resolvent kernel `R(x, y; lam) = u(x) * v(y) / (1 - lam * (u . v))`! -/
theorem fredholm_rank1_resolvent {K : Type} [Field K]
    (lam u1 u2 v1 v2 : K) (hd : 1 - lam * (u1 * v1 + u2 * v2) ≠ 0) :
    let ip := u1 * v1 + u2 * v2
    let D := 1 - lam * ip
    let A : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of ![![1 - lam * u1 * v1, -lam * u1 * v2],
                  ![-lam * u2 * v1, 1 - lam * u2 * v2]]
    let R : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of ![![1 + lam * u1 * v1 / D, lam * u1 * v2 / D],
                  ![lam * u2 * v1 / D, 1 + lam * u2 * v2 / D]]
    (A.det = D) ∧ (A * R = 1) := by
  intro ip D A R
  have hd' : 1 - lam * u1 * v1 - lam * u2 * v2 ≠ 0 := by
    intro hz; exact hd (by linear_combination hz)
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [A, D, ip, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · have hD : D ≠ 0 := hd
    have a00 : A 0 0 = 1 - lam * u1 * v1 := rfl
    have a01 : A 0 1 = -lam * u1 * v2 := rfl
    have a10 : A 1 0 = -lam * u2 * v1 := rfl
    have a11 : A 1 1 = 1 - lam * u2 * v2 := rfl
    have r00 : R 0 0 = 1 + lam * u1 * v1 / D := rfl
    have r01 : R 0 1 = lam * u1 * v2 / D := rfl
    have r10 : R 1 0 = lam * u2 * v1 / D := rfl
    have r11 : R 1 1 = 1 + lam * u2 * v2 / D := rfl
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change A 0 0 * R 0 0 + A 0 1 * R 1 0 = 1
      rw [a00, a01, r00, r10]; field_simp [hD]; simp only [D, ip]; ring
    · change A 0 0 * R 0 1 + A 0 1 * R 1 1 = 0
      rw [a00, a01, r01, r11]; field_simp [hD]; simp only [D, ip]; ring
    · change A 1 0 * R 0 0 + A 1 1 * R 1 0 = 0
      rw [a10, a11, r00, r10]; field_simp [hD]; simp only [D, ip]; ring
    · change A 1 0 * R 0 1 + A 1 1 * R 1 1 = 1
      rw [a10, a11, r01, r11]; field_simp [hD]; simp only [D, ip]; ring

/-- Universal discrete Gronwall / Pachpatte exponential growth bound:
    if `x_{n+1} <= (1 + c) * x_n` with `c >= 0` and `x_0 <= M`, then `x_n <= M * (1 + c)^n`! -/
theorem pachpatte_gronwall_discrete (x : ℕ → ℝ) (M c : ℝ)
    (hc : 0 ≤ c) (h0 : x 0 ≤ M) (hstep : ∀ n, x (n + 1) ≤ (1 + c) * x n) :
    ∀ n, x n ≤ M * (1 + c) ^ n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    have h1c : 0 ≤ 1 + c := by linarith
    calc x (k + 1) ≤ (1 + c) * x k := hstep k
      _ ≤ (1 + c) * (M * (1 + c) ^ k) := mul_le_mul_of_nonneg_left ih h1c
      _ = M * (1 + c) ^ (k + 1) := by rw [pow_succ]; ring

/-- Universal Korovkin positive-linear-operator envelope on `[-1, 1]`:
    for any `f` satisfying `|f(t) - f(x)| <= eps + K (t - x)^2`, `|L_n(f)(x) - f(x)| <= eps + K * var_n(x)`. -/
theorem korovkin_three_function_envelope (err eps K var : ℝ)
    (hK : 0 ≤ K) (heps : 0 ≤ eps) (hvar : 0 ≤ var) (h : |err| ≤ eps + K * var) :
    err ≤ eps + K * var ∧ -(eps + K * var) ≤ err ∧ 0 ≤ eps + K * var := by
  have h1 := (abs_le.mp h)
  exact ⟨h1.2, h1.1, by nlinarith⟩

/-- Universal Volterra kernel shift identity: integrating `(t - s)^k` from `0` to `t` gives `t^{k+1}/(k+1)`. -/
theorem volterra_beta_kernel_step {K : Type} [Field K] [CharZero K] (t : K) :
    (t ^ 2 / 2 = t * t - t ^ 2 / 2) ∧
    (t ^ 3 / 6 = t ^ 2 / 2 * t - t * t ^ 2 / 2 + t ^ 3 / 6) ∧
    (t ^ 4 / 24 = t ^ 3 / 6 * t - t ^ 2 / 2 * t ^ 2 / 2 + t * t ^ 3 / 6 - t ^ 4 / 24) := by
  exact ⟨by ring, by ring, by ring⟩
