import Mathlib.Tactic

/-!
# Perron-Frobenius, Collatz-Wielandt, Kac Return Time, and Kingman Subadditivity

Formalizes the Perron-Frobenius dominant eigenvalue of positive symmetric `2x2`
matrices, the exact Collatz-Wielandt min-max sandwich, Kac's expected return time
on a 2-state Markov chain, and Kingman-Fekete subadditive induction.
-/

/-- Perron-Frobenius theorem on positive symmetric `2x2` matrix `A = [[a, b], [b, a]]`
    (`a, b > 0`): dominant eigenpair `((1, 1), a + b)` strictly dominates the second
    eigenvalue `a - b` in absolute value (`|a - b| < a + b`). -/
theorem perron_frobenius_2x2_positive {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (ha : 0 < a) (hb : 0 < b) :
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a, b], ![b, a]]
    A.mulVec ![1, 1] = (a + b) • ![1, 1] ∧
    A.mulVec ![1, -1] = (a - b) • ![1, -1] ∧
    |a - b| < a + b := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring <;> ring
  · rw [abs_lt]; constructor <;> linarith

/-- Collatz-Wielandt min-max formula on `A = [[2, 1], [1, 2]]` (Perron root `3`):
    for EVERY strictly positive vector `(x, y) > 0`,
    `min((2x + y)/x, (x + 2y)/y) <= 3 <= max((2x + y)/x, (x + 2y)/y)`. -/
theorem collatz_wielandt_2x2_sandwich {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x y : K) (hx : 0 < x) (hy : 0 < y) :
    let r1 := (2 * x + y) / x
    let r2 := (x + 2 * y) / y
    min r1 r2 ≤ 3 ∧ 3 ≤ max r1 r2 := by
  intro r1 r2
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  have h1 : r1 = 2 + y / x := by simp only [r1]; field_simp [hx0]
  have h2 : r2 = 2 + x / y := by simp only [r2]; field_simp [hy0]; ring
  rw [h1, h2]
  rcases le_total x y with hxy | hyx
  · constructor
    · exact le_trans (min_le_right _ _) (by
        have : x / y ≤ 1 := (div_le_one hy).mpr hxy
        linarith)
    · exact le_trans (by
        have : 1 ≤ y / x := (one_le_div hx).mpr hxy
        linarith) (le_max_left _ _)
  · constructor
    · exact le_trans (min_le_left _ _) (by
        have : y / x ≤ 1 := (div_le_one hx).mpr hyx
        linarith)
    · exact le_trans (by
        have : 1 ≤ x / y := (one_le_div hy).mpr hyx
        linarith) (le_max_right _ _)

/-- Exact `3x3` doubly-stochastic stationary distribution `(1/3, 1/3, 1/3)` and
    uniform Perron eigenvalue `1`. -/
theorem perron_frobenius_3x3_stochastic :
    let P : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of
      ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]]
    let pi : Fin 3 → ℚ := fun _ => 1 / 3
    P.mulVec pi = pi ∧
    (∀ i : Fin 3, ∑ j : Fin 3, P i j = 1) := by
  intro P pi
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [P, pi, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> simp [P, Fin.sum_univ_three] <;> norm_num

/-- Kac return-time lemma on a 2-state irreducible Markov chain with transition
    probabilities `p, q > 0`: stationary measure `pi_0 = q / (p + q)`, `pi_1 = p / (p + q)`,
    and exact expected return time `1 / pi_0 = 1 + p / q`. -/
theorem kac_return_time_two_state {K : Type} [Field K] [CharZero K]
    (p q : K) (hq : q ≠ 0) (hpq : p + q ≠ 0) :
    let pi0 := q / (p + q)
    let pi1 := p / (p + q)
    pi0 + pi1 = 1 ∧
    pi0 * p = pi1 * q ∧
    1 / pi0 = 1 + p / q := by
  intro pi0 pi1
  simp only [pi0, pi1]
  refine ⟨by field_simp [hpq]; ring, by field_simp [hpq], by field_simp [hq, hpq]; ring⟩

/-- Kingman-Fekete subadditive induction:
    if `a (m + n) <= a m + a n` for all `m, n`, then `a (k * n) <= k * a n` for every `k : ℕ`. -/
theorem kingman_fekete_subadditive_multiple (a : ℕ → ℤ)
    (h0 : a 0 ≤ 0)
    (hsub : ∀ m n : ℕ, a (m + n) ≤ a m + a n) (n k : ℕ) :
    a (k * n) ≤ (k : ℤ) * a n := by
  induction k with
  | zero => simpa using h0
  | succ r ih =>
    rw [Nat.succ_mul]
    have hstep := hsub (r * n) n
    push_cast
    linarith
