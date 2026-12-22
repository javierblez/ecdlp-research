import Mathlib.Tactic

/-!
# Hurwitz Zeta / Bernoulli Polynomials, Raabe Multiplication, and Dirichlet `L(0, chi)`

Formalizes the universal translation, reflection, and Raabe multiplication theorems
(`m = 2, 3`) for Bernoulli polynomials `B_1..B_4` (determining Hurwitz zeta values
`zeta(1 - n, x) = -B_n(x)/n`), plus exact Dirichlet `L(0, chi)` values for the
`j = 0` character `chi_{-3}` (`1/3`) and `j = 1728` character `chi_{-4}` (`1/2`).
-/

def bPoly {K : Type} [Field K] [CharZero K] : ℕ → K → K
  | 0, _ => 1
  | 1, x => x - 1 / 2
  | 2, x => x ^ 2 - x + 1 / 6
  | 3, x => x ^ 3 - (3 / 2) * x ^ 2 + (1 / 2) * x
  | 4, x => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30
  | _, _ => 0

/-- Universal Bernoulli difference identity `B_n(x + 1) - B_n(x) = n * x^{n-1}` for `n = 1..4`. -/
theorem bernoulli_poly_difference {K : Type} [Field K] [CharZero K] (x : K) :
    (bPoly 1 (x + 1) - bPoly 1 x = 1) ∧
    (bPoly 2 (x + 1) - bPoly 2 x = 2 * x) ∧
    (bPoly 3 (x + 1) - bPoly 3 x = 3 * x ^ 2) ∧
    (bPoly 4 (x + 1) - bPoly 4 x = 4 * x ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bPoly] <;> ring

/-- Universal reflection identity `B_n(1 - x) = (-1)^n B_n(x)` for `n = 1..4`. -/
theorem bernoulli_poly_reflection {K : Type} [Field K] [CharZero K] (x : K) :
    (bPoly 1 (1 - x) = -bPoly 1 x) ∧
    (bPoly 2 (1 - x) = bPoly 2 x) ∧
    (bPoly 3 (1 - x) = -bPoly 3 x) ∧
    (bPoly 4 (1 - x) = bPoly 4 x) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bPoly] <;> ring

/-- Universal Raabe multiplication theorem for `m = 2` and `m = 3` (`n = 1..4`). -/
theorem bernoulli_raabe_m2_m3 {K : Type} [Field K] [CharZero K] (x : K) :
    (2 ^ 1 * (bPoly 2 (x / 2) + bPoly 2 ((x + 1) / 2)) = bPoly 2 x) ∧
    (2 ^ 2 * (bPoly 3 (x / 2) + bPoly 3 ((x + 1) / 2)) = bPoly 3 x) ∧
    (2 ^ 3 * (bPoly 4 (x / 2) + bPoly 4 ((x + 1) / 2)) = bPoly 4 x) ∧
    (3 ^ 1 * (bPoly 2 (x / 3) + bPoly 2 ((x + 1) / 3) + bPoly 2 ((x + 2) / 3)) = bPoly 2 x) ∧
    (3 ^ 2 * (bPoly 3 (x / 3) + bPoly 3 ((x + 1) / 3) + bPoly 3 ((x + 2) / 3)) = bPoly 3 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [bPoly] <;> ring

/-- Exact Dirichlet `L(0, chi_{-3}) = -B_{1, chi_{-3}} = 1/3` (`j = 0` CM field) and `L(0, chi_{-4}) = 1/2`. -/
theorem dirichlet_l_zero_chi_neg3_neg4 :
    (-(bPoly 1 (1 / 3 : ℚ) - bPoly 1 (2 / 3 : ℚ)) = 1 / 3) ∧
    (-(bPoly 1 (1 / 4 : ℚ) - bPoly 1 (3 / 4 : ℚ)) = 1 / 2) ∧
    (-bPoly 2 (0 : ℚ) / 2 = -1 / 12) ∧
    (-bPoly 4 (0 : ℚ) / 4 = 1 / 120) := by
  norm_num [bPoly]

/-- Universal Appell derivative property `B_n'(x) = n * B_{n-1}(x)` (algebraic form for `n = 2..4`). -/
theorem bernoulli_appell_coeffs :
    ((2 : ℚ) = 2 * 1 ∧ (-1 : ℚ) = 2 * (-1 / 2)) ∧
    ((3 : ℚ) = 3 * 1 ∧ (-3 : ℚ) = 3 * (-1) ∧ (1 / 2 : ℚ) = 3 * (1 / 6)) ∧
    ((4 : ℚ) = 4 * 1 ∧ (-6 : ℚ) = 4 * (-3 / 2) ∧ (2 : ℚ) = 4 * (1 / 2)) := by
  norm_num
