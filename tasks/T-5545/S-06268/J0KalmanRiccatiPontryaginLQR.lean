import Mathlib.Tactic

/-!
# Kalman Filter, Riccati DARE, LQR Completion, and Pontryagin Minimum Principle

Formalizes the exact optimal scalar Kalman gain and precision additivity, the
scalar discrete algebraic Riccati fixed-point equivalence, 1-step LQR Bellman
completion of the square, the Pontryagin quadratic Hamiltonian minimizer, and
the `2x2` companion-form Kalman controllability rank condition.
-/

/-- Optimal scalar Kalman gain `K = P / (P + R)` uniquely minimizes posterior
    variance `P_post(k) = (1 - k)^2 * P + k^2 * R`, achieving `P * R / (P + R)`
    and exact Fisher precision additivity `1 / P_post = 1 / P + 1 / R`. -/
theorem kalman_filter_scalar_gain {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (P R k : K) (hP : 0 < P) (hR : 0 < R) :
    let Kopt := P / (P + R)
    let Ppost (gain : K) := (1 - gain) ^ 2 * P + gain ^ 2 * R
    Ppost Kopt = P * R / (P + R) ∧
    Ppost Kopt ≤ Ppost k ∧
    1 / Ppost Kopt = 1 / P + 1 / R := by
  intro Kopt Ppost
  have hPR : 0 < P + R := by linarith
  have hPR0 : P + R ≠ 0 := ne_of_gt hPR
  have hP0 : P ≠ 0 := ne_of_gt hP
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hopt : Ppost Kopt = P * R / (P + R) := by
    simp only [Ppost, Kopt]
    field_simp [hPR0]
    ring
  refine ⟨hopt, ?_, ?_⟩
  · have hdiff : Ppost k - Ppost Kopt = (P + R) * (k - Kopt) ^ 2 := by
      rw [hopt]
      simp only [Ppost, Kopt]
      field_simp [hPR0]
      ring
    have hnn : 0 ≤ (P + R) * (k - Kopt) ^ 2 := mul_nonneg (le_of_lt hPR) (sq_nonneg _)
    linarith
  · rw [hopt]
    field_simp [hP0, hR0, hPR0]
    ring

/-- Scalar discrete algebraic Riccati equation (DARE) fixed-point equivalence:
    for `P > 0`, `R > 0`, `P = Q + P * R / (P + R)` holds if and only if
    `P^2 - Q * P - Q * R = 0`. -/
theorem riccati_scalar_dare_fixed_point {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (P Q R : K) (hP : 0 < P) (hR : 0 < R) :
    (P = Q + P * R / (P + R)) ↔ (P ^ 2 - Q * P - Q * R = 0) := by
  have hPR : P + R ≠ 0 := by linarith
  constructor
  · intro h
    have hm : P * (P + R) = Q * (P + R) + P * R := by
      calc P * (P + R) = (Q + P * R / (P + R)) * (P + R) := by rw [← h]
        _ = Q * (P + R) + P * R := by field_simp [hPR]
    linarith
  · intro hq
    field_simp [hPR]
    linarith

/-- 1-step scalar LQR Bellman completion of the square:
    with `S = R + P * b^2 ≠ 0` and optimal feedback `u* = -(a * b * P / S) * x`,
    `Q * x^2 + R * u^2 + P * (a * x + b * u)^2` decomposes exactly into
    `S * (u - u*)^2 + (Q + a^2 * P * R / S) * x^2`. -/
theorem lqr_bellman_value_completion {K : Type} [Field K] [CharZero K]
    (a b Q R P x u : K) (hS : R + P * b ^ 2 ≠ 0) :
    let S := R + P * b ^ 2
    let us := -(a * b * P / S) * x
    Q * x ^ 2 + R * u ^ 2 + P * (a * x + b * u) ^ 2 =
      S * (u - us) ^ 2 + (Q + a ^ 2 * P * R / S) * x ^ 2 := by
  intro S us
  simp only [us]
  have hS0 : S ≠ 0 := hS
  field_simp [hS0]
  simp only [S]
  ring

/-- Pontryagin minimum principle for a quadratic control Hamiltonian
    `H(x, u, lam) = Q * x^2 / 2 + R * u^2 / 2 + lam * (a * x + b * u)` with `R > 0`:
    the unique minimizer `u* = -lam * b / R` satisfies
    `H(x, u, lam) - H(x, u*, lam) = (R / 2) * (u - u*)^2 ≥ 0`. -/
theorem pontryagin_minimum_quadratic_hamiltonian {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b Q R x u lam : K) (hR : 0 < R) :
    let H (ctrl : K) := Q * x ^ 2 / 2 + R * ctrl ^ 2 / 2 + lam * (a * x + b * ctrl)
    let us := -(lam * b) / R
    H u - H us = (R / 2) * (u - us) ^ 2 ∧
    H us ≤ H u := by
  intro H us
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hdiff : H u - H us = (R / 2) * (u - us) ^ 2 := by
    simp only [H, us]
    field_simp [hR0]
    ring
  refine ⟨hdiff, ?_⟩
  have hnn : 0 ≤ (R / 2) * (u - us) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Kalman controllability rank condition for the `2x2` companion-form linear system
    `A = [[0, 1], [-a, -b]]`, `B = [0, 1]^T`:
    the controllability matrix `[B, A * B]` has determinant `-1 ≠ 0` for all `a, b`. -/
theorem kalman_matrix_2x2_controllability {R : Type} [CommRing R] [Nontrivial R]
    (a b : R) :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![-a, -b]]
    let B : Fin 2 → R := ![0, 1]
    let AB := A.mulVec B
    let C : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![B 0, AB 0], ![B 1, AB 1]]
    C.det = -1 ∧ C.det ≠ 0 := by
  intro A B AB C
  have hdet : C.det = -1 := by
    rw [Matrix.det_fin_two]
    simp [C, AB, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact neg_ne_zero.mpr one_ne_zero
