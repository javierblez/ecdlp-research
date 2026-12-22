import Mathlib.Tactic

/-!
# Toeplitz, Levinson-Durbin, Wiener Filter, Hankel Moments, and Nyquist Aliasing

Formalizes exact algebraic identities in signal processing and spectral estimation:
the `3x3` symmetric Toeplitz Levinson-Durbin / Yule-Walker solution and positive
prediction error, optimal scalar Wiener filtering, Hamburger/Hankel `2x2` moment
positivity, `4`-point Wiener-Khinchin autocorrelation identity, and Nyquist
aliasing congruence.
-/

/-- Exact `3x3` symmetric Toeplitz Levinson-Durbin / Yule-Walker recursion:
    for normalized autocorrelation `(1, r1, r2)` with `|r1| < 1`, setting
    reflection coefficients `k1 = -r1`, `k2 = -(r2 + k1*r1)/(1 - k1^2)`,
    predictor `[1, k1 + k2*k1, k2]`, and error `E2 = (1 - k1^2)*(1 - k2^2)`
    solves `T_3 * a = [E2, 0, 0]^T` identically! -/
theorem toeplitz_levinson_durbin_3x3 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r1 r2 : K) (hr1 : |r1| < 1) :
    let k1 := -r1
    let E1 := 1 - k1 ^ 2
    let k2 := -(r2 + k1 * r1) / E1
    let a1 := k1 + k2 * k1
    let a2 := k2
    let E2 := E1 * (1 - k2 ^ 2)
    let T : Matrix (Fin 3) (Fin 3) K := Matrix.of
      ![![1, r1, r2], ![r1, 1, r1], ![r2, r1, 1]]
    0 < E1 ∧
    T.mulVec ![1, a1, a2] = ![E2, 0, 0] := by
  intro k1 E1 k2 a1 a2 E2 T
  have hE1 : 0 < E1 := by
    simp only [E1, k1]
    have h := abs_lt.mp hr1
    nlinarith
  have hE1ne : E1 ≠ 0 := ne_of_gt hE1
  refine ⟨hE1, ?_⟩
  ext i; fin_cases i <;>
    (simp [T, a1, a2, E2, k2, Matrix.mulVec, dotProduct, Fin.sum_univ_three];
     field_simp [hE1ne];
     simp only [E1, k1];
     ring)

/-- Optimal scalar Wiener filter gain `H* = Sxx / (Sxx + Snn)` uniquely minimizes
    the linear estimation MSE `(H - 1)^2 * Sxx + H^2 * Snn`, achieving exact
    minimum MSE `Sxx * Snn / (Sxx + Snn)`. -/
theorem wiener_filter_optimal_gain {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (Sxx Snn H : K) (hx : 0 < Sxx) (hn : 0 < Snn) :
    let Hopt := Sxx / (Sxx + Snn)
    let mse (g : K) := (g - 1) ^ 2 * Sxx + g ^ 2 * Snn
    mse Hopt = Sxx * Snn / (Sxx + Snn) ∧
    mse H - mse Hopt = (Sxx + Snn) * (H - Hopt) ^ 2 ∧
    mse Hopt ≤ mse H := by
  intro Hopt mse
  have hs : 0 < Sxx + Snn := by linarith
  have hs0 : Sxx + Snn ≠ 0 := ne_of_gt hs
  have hopt : mse Hopt = Sxx * Snn / (Sxx + Snn) := by
    simp only [mse, Hopt]; field_simp [hs0]; ring
  have hgap : mse H - mse Hopt = (Sxx + Snn) * (H - Hopt) ^ 2 := by
    rw [hopt]; simp only [mse, Hopt]; field_simp [hs0]; ring
  exact ⟨hopt, hgap, by linarith [mul_nonneg (le_of_lt hs) (sq_nonneg (H - Hopt))]⟩

/-- Hamburger / Hankel `2x2` moment matrix positive semidefiniteness:
    for ANY finite nonnegative measure `w : α → ℚ` and nodes `x : α → ℚ`,
    `m0 * m2 - m1^2 = (1/2) * ∑_{i,j} w_i * w_j * (x_i - x_j)^2 ≥ 0`. -/
theorem hankel_2x2_moment_psd {α : Type*} [Fintype α]
    (w x : α → ℚ) (hw : ∀ i : α, 0 ≤ w i) :
    let m0 := ∑ i : α, w i
    let m1 := ∑ i : α, w i * x i
    let m2 := ∑ i : α, w i * x i ^ 2
    2 * (m0 * m2 - m1 ^ 2) = ∑ i : α, ∑ j : α, w i * w j * (x i - x j) ^ 2 ∧
    m1 ^ 2 ≤ m0 * m2 := by
  intro m0 m1 m2
  have hid : ∑ i : α, ∑ j : α, w i * w j * (x i - x j) ^ 2 = 2 * (m0 * m2 - m1 ^ 2) := by
    have hexp : ∀ i j : α,
        w i * w j * (x i - x j) ^ 2 =
          (w i * x i ^ 2) * w j - 2 * (w i * x i) * (w j * x j) + w i * (w j * x j ^ 2) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : α, ∑ j : α, (w i * x i ^ 2) * w j) = m2 * m0 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
    have h2 : (∑ i : α, ∑ j : α, 2 * (w i * x i) * (w j * x j)) = 2 * m1 * m1 := by
      have : ∀ i : α, (∑ j : α, 2 * (w i * x i) * (w j * x j)) =
          (2 * (w i * x i)) * m1 := fun i => (Finset.mul_sum _ _ _).symm
      simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
    have h3 : (∑ i : α, ∑ j : α, w i * (w j * x j ^ 2)) = m0 * m2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
    rw [h1, h2, h3]
    ring
  refine ⟨hid.symm, ?_⟩
  have hnn : 0 ≤ ∑ i : α, ∑ j : α, w i * w j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)))
  linarith

/-- `4`-point Wiener-Khinchin circular autocorrelation DFT identities:
    `∑_k R_k = |X_0|^2` and alternating sum `R_0 - R_1 + R_2 - R_3 = |X_2|^2`. -/
theorem wiener_khinchin_4point {R : Type} [CommRing R] (x0 x1 x2 x3 : R) :
    let R0 := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2
    let R1 := x0 * x1 + x1 * x2 + x2 * x3 + x3 * x0
    let R2 := 2 * (x0 * x2 + x1 * x3)
    R0 + 2 * R1 + R2 = (x0 + x1 + x2 + x3) ^ 2 ∧
    R0 - 2 * R1 + R2 = (x0 - x1 + x2 - x3) ^ 2 := by
  intro R0 R1 R2
  exact ⟨by simp only [R0, R1, R2]; ring, by simp only [R0, R1, R2]; ring⟩

/-- Nyquist-Shannon discrete aliasing congruence:
    shifting digital frequency `k` by any integer multiple `m * N` produces the
    identical phase modulo `N` at every sample index `n : ℤ`. -/
theorem nyquist_aliasing_congruence (k m N n : ℤ) :
    ((k + m * N) * n) ≡ (k * n) [ZMOD N] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-(m * n), by ring⟩
