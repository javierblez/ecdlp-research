import Mathlib.Tactic

/-!
Elementary 2-by-2 spectral bounds, Hadamard and Fischer inequalities,
and the finite Neumann telescope.
-/

/-- Discriminant of the characteristic polynomial of `[[a, b], [b, c]]`. -/
noncomputable def rayleighDisc (a b c : ℝ) : ℝ :=
  (a - c) ^ 2 + 4 * b ^ 2

/-- Larger eigenvalue of the symmetric matrix `[[a, b], [b, c]]`. -/
noncomputable def rayleighMax (a b c : ℝ) : ℝ :=
  (a + c + Real.sqrt (rayleighDisc a b c)) / 2

/-- Smaller eigenvalue of the symmetric matrix `[[a, b], [b, c]]`. -/
noncomputable def rayleighMin (a b c : ℝ) : ℝ :=
  (a + c - Real.sqrt (rayleighDisc a b c)) / 2

lemma rayleighDisc_nonneg (a b c : ℝ) : 0 ≤ rayleighDisc a b c := by
  unfold rayleighDisc
  nlinarith [sq_nonneg (a - c), sq_nonneg b]

lemma sqrt_disc_sq (a b c : ℝ) :
    Real.sqrt (rayleighDisc a b c) ^ 2 = rayleighDisc a b c :=
  Real.sq_sqrt (rayleighDisc_nonneg a b c)

lemma sqrt_disc_ge_abs (a b c : ℝ) :
    |a - c| ≤ Real.sqrt (rayleighDisc a b c) := by
  have hs : 0 ≤ Real.sqrt (rayleighDisc a b c) := Real.sqrt_nonneg _
  have hsq := sqrt_disc_sq a b c
  have habs : |a - c| ^ 2 = (a - c) ^ 2 := sq_abs (a - c)
  have hle : |a - c| ^ 2 ≤ Real.sqrt (rayleighDisc a b c) ^ 2 := by
    rw [habs, hsq]
    unfold rayleighDisc
    nlinarith [sq_nonneg b]
  exact (sq_le_sq₀ (abs_nonneg _) hs).1 hle

lemma rayleighMax_ge_diag (a b c : ℝ) :
    a ≤ rayleighMax a b c ∧ c ≤ rayleighMax a b c := by
  have hs := sqrt_disc_ge_abs a b c
  constructor
  · have : a - c ≤ |a - c| := le_abs_self _
    unfold rayleighMax
    linarith
  · have : c - a ≤ |a - c| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    unfold rayleighMax
    linarith

lemma rayleighMin_le_diag (a b c : ℝ) :
    rayleighMin a b c ≤ a ∧ rayleighMin a b c ≤ c := by
  have hs := sqrt_disc_ge_abs a b c
  constructor
  · have : c - a ≤ |a - c| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    unfold rayleighMin
    linarith
  · have : a - c ≤ |a - c| := le_abs_self _
    unfold rayleighMin
    linarith

lemma rayleighMax_char (a b c : ℝ) :
    rayleighMax a b c ^ 2 - (a + c) * rayleighMax a b c + (a * c - b ^ 2) = 0 := by
  have hsq := sqrt_disc_sq a b c
  unfold rayleighMax rayleighDisc at *
  nlinarith

lemma rayleighMin_char (a b c : ℝ) :
    rayleighMin a b c ^ 2 - (a + c) * rayleighMin a b c + (a * c - b ^ 2) = 0 := by
  have hsq := sqrt_disc_sq a b c
  unfold rayleighMin rayleighDisc at *
  nlinarith

/-- The quadratic form of a symmetric 2-by-2 matrix is bounded by its eigenvalues. -/
theorem rayleigh_quotient_bounds_2x2 (a b c x y : ℝ) :
    rayleighMin a b c * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ∧
      a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ≤ rayleighMax a b c * (x ^ 2 + y ^ 2) := by
  have hmax := rayleighMax_ge_diag a b c
  have hmin := rayleighMin_le_diag a b c
  have hcharMax := rayleighMax_char a b c
  have hcharMin := rayleighMin_char a b c
  constructor
  · -- lower bound: q - lambdaMin * r ≥ 0
    set lam := rayleighMin a b c
    have ha : 0 ≤ a - lam := by linarith [hmin.1]
    have hc : 0 ≤ c - lam := by linarith [hmin.2]
    have hdet : (a - lam) * (c - lam) - b ^ 2 = 0 := by
      linarith [hcharMin]
    by_cases hzero : a - lam = 0
    · have hb : b = 0 := by
        have : b ^ 2 = 0 := by nlinarith [hdet, hzero]
        exact sq_eq_zero_iff.mp this
      have haeq : a = lam := by linarith
      have hform :
          a * x ^ 2 + 2 * b * x * y + c * y ^ 2 - lam * (x ^ 2 + y ^ 2) =
            (c - lam) * y ^ 2 := by
        rw [hb, haeq]
        ring
      have : 0 ≤ (c - lam) * y ^ 2 := mul_nonneg hc (sq_nonneg y)
      linarith
    · have hpos : 0 < a - lam := lt_of_le_of_ne ha (Ne.symm hzero)
      have hsq :
          (a - lam) *
              (a * x ^ 2 + 2 * b * x * y + c * y ^ 2 - lam * (x ^ 2 + y ^ 2)) =
            ((a - lam) * x + b * y) ^ 2 := by
        have : (a - lam) * (c - lam) = b ^ 2 := by linarith [hdet]
        nlinarith
      have hnonneg :
          0 ≤ (a - lam) *
            (a * x ^ 2 + 2 * b * x * y + c * y ^ 2 - lam * (x ^ 2 + y ^ 2)) := by
        rw [hsq]
        exact sq_nonneg _
      nlinarith
  · set lam := rayleighMax a b c
    have ha : 0 ≤ lam - a := by linarith [hmax.1]
    have hc : 0 ≤ lam - c := by linarith [hmax.2]
    have hdet : (lam - a) * (lam - c) - b ^ 2 = 0 := by
      linarith [hcharMax]
    by_cases hzero : lam - a = 0
    · have hb : b = 0 := by
        have : b ^ 2 = 0 := by nlinarith [hdet, hzero]
        exact sq_eq_zero_iff.mp this
      have haeq : a = lam := by linarith
      have hform :
          lam * (x ^ 2 + y ^ 2) - (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
            (lam - c) * y ^ 2 := by
        rw [hb, haeq]
        ring
      have : 0 ≤ (lam - c) * y ^ 2 := mul_nonneg hc (sq_nonneg y)
      linarith
    · have hpos : 0 < lam - a := lt_of_le_of_ne ha (Ne.symm hzero)
      have hsq :
          (lam - a) *
              (lam * (x ^ 2 + y ^ 2) - (a * x ^ 2 + 2 * b * x * y + c * y ^ 2)) =
            ((lam - a) * x - b * y) ^ 2 := by
        have : (lam - a) * (lam - c) = b ^ 2 := by linarith [hdet]
        nlinarith
      have hnonneg :
          0 ≤ (lam - a) *
            (lam * (x ^ 2 + y ^ 2) - (a * x ^ 2 + 2 * b * x * y + c * y ^ 2)) := by
        rw [hsq]
        exact sq_nonneg _
      nlinarith

/-- A uniform quadratic perturbation moves a Rayleigh bound by at most its size. -/
theorem weyl_containment_2x2
    (a b c e11 e12 e22 m M eps x y : ℝ)
    (hbound :
      m * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ∧
        a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ≤ M * (x ^ 2 + y ^ 2))
    (hpert :
      |e11 * x ^ 2 + 2 * e12 * x * y + e22 * y ^ 2| ≤ eps * (x ^ 2 + y ^ 2)) :
    (m - eps) * (x ^ 2 + y ^ 2) ≤
        (a + e11) * x ^ 2 + 2 * (b + e12) * x * y + (c + e22) * y ^ 2 ∧
      (a + e11) * x ^ 2 + 2 * (b + e12) * x * y + (c + e22) * y ^ 2 ≤
        (M + eps) * (x ^ 2 + y ^ 2) := by
  have habs := abs_le.mp hpert
  constructor <;> nlinarith

/-- Squared Hadamard inequality for two columns in `ℝ^2`. -/
theorem hadamard_inequality_2x2 (a b c d : ℝ) :
    (a * d - b * c) ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * b + c * d)]

/-- Fischer's inequality for a 2-by-2 positive semidefinite matrix. -/
theorem fischer_inequality_2x2 (a b c : ℝ)
    (_hdet : 0 ≤ a * c - b ^ 2) :
    a * c - b ^ 2 ≤ a * c := by
  nlinarith [sq_nonneg b]

/-- Finite Neumann telescope: `(1 - x) * ∑_{k=0}^n x^k = 1 - x^(n+1)`. -/
theorem neumann_series_telescope {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 - x) * ∑ k ∈ Finset.range (n + 1), x ^ k = 1 - x ^ (n + 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring
