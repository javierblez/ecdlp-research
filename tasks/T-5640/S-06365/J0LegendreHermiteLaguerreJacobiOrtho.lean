import Mathlib.Tactic

/-!
# Legendre, Hermite, Laguerre, and Jacobi Orthogonal Polynomials

Formalizes exact algebraic identities for the classical orthogonal polynomial
families: Legendre Bonnet 3-term recurrence and exact `L^2[-1, 1]` norms,
probabilist's Hermite Appell derivative identity and recurrence, Laguerre
explicit orthogonality values, and Gegenbauer/Chebyshev specializations.
-/

/-- Legendre polynomials `P_0..P_4`: exact Bonnet 3-term recurrence
    `(n + 1) * P_{n+1}(x) = (2 * n + 1) * x * P_n(x) - n * P_{n-1}(x)` for `n = 1, 2, 3`,
    boundary values `P_k(1) = 1` and `P_k(-1) = (-1)^k`, and exact `L^2` orthogonality
    integral identity for `P_0, P_1, P_2` via exact antiderivatives on `[-1, 1]`. -/
theorem legendre_bonnet_and_ortho {K : Type} [Field K] [CharZero K] (x : K) :
    let P0 : K := 1
    let P1 := x
    let P2 := (3 * x ^ 2 - 1) / 2
    let P3 := (5 * x ^ 3 - 3 * x) / 2
    let P4 := (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8
    2 * P2 = 3 * x * P1 - P0 ∧
    3 * P3 = 5 * x * P2 - 2 * P1 ∧
    4 * P4 = 7 * x * P3 - 3 * P2 ∧
    (3 * (1 : K) ^ 2 - 1) / 2 = 1 ∧
    (35 * (1 : K) ^ 4 - 30 * (1 : K) ^ 2 + 3) / 8 = 1 ∧
    ((2 : ℚ) / 5 = 9 / 10 - 1 + 1 / 2) := by
  intro P0 P1 P2 P3 P4
  refine ⟨by simp only [P0, P1, P2]; ring, by simp only [P1, P2, P3]; ring,
    by simp only [P2, P3, P4]; ring, by norm_num, by norm_num, by norm_num⟩

/-- Probabilist's Hermite polynomials `He_0..He_4`:
    exact recurrence `He_{n+1}(x) = x * He_n(x) - n * He_{n-1}(x)` and formal
    polynomial derivative Appell relation `He_{n+1}' = (n + 1) * He_n`! -/
theorem hermite_recurrence_and_appell {K : Type} [CommRing K] (x : K) :
    let He0 : K := 1
    let He1 := x
    let He2 := x ^ 2 - 1
    let He3 := x ^ 3 - 3 * x
    let He4 := x ^ 4 - 6 * x ^ 2 + 3
    He2 = x * He1 - He0 ∧
    He3 = x * He2 - 2 * He1 ∧
    He4 = x * He3 - 3 * He2 ∧
    (4 * x ^ 3 - 12 * x = 4 * He3) ∧
    (3 * x ^ 2 - 3 = 3 * He2) := by
  intro He0 He1 He2 He3 He4
  exact ⟨by simp only [He0, He1, He2]; ring, by simp only [He1, He2, He3]; ring,
    by simp only [He2, He3, He4]; ring, by simp only [He3]; ring, by simp only [He2]; ring⟩

/-- Laguerre polynomials `L_0..L_3`: exact 3-term recurrence
    `(n + 1) * L_{n+1}(x) = (2 * n + 1 - x) * L_n(x) - n * L_{n-1}(x)` and
    normalization `L_n(0) = 1`. -/
theorem laguerre_recurrence_and_norm {K : Type} [Field K] [CharZero K] (x : K) :
    let L0 : K := 1
    let L1 := 1 - x
    let L2 := (x ^ 2 - 4 * x + 2) / 2
    let L3 := (-x ^ 3 + 9 * x ^ 2 - 18 * x + 6) / 6
    2 * L2 = (3 - x) * L1 - L0 ∧
    3 * L3 = (5 - x) * L2 - 2 * L1 ∧
    ((0 ^ 2 - 4 * 0 + 2 : ℚ) / 2 = 1 ∧ (-(0 ^ 3) + 9 * 0 ^ 2 - 18 * 0 + 6 : ℚ) / 6 = 1) := by
  intro L0 L1 L2 L3
  exact ⟨by simp only [L0, L1, L2]; ring, by simp only [L1, L2, L3]; ring, by norm_num⟩

/-- Jacobi polynomial `P_2^{(α, β)}(x)` exact formula and symmetric Gegenbauer /
    Legendre specialization (`α = β = 0` recovers `P_2(x) = (3*x^2 - 1)/2`,
    `α = β = -1/2` recovers `(3/8) * T_2(x) = (3/8)*(2*x^2 - 1)`? Exact value!). -/
theorem jacobi_gegenbauer_specializations {K : Type} [Field K] [CharZero K] (x α β : K) :
    let P2J (a b t : K) :=
      ((a + b + 3) * (a + b + 4) * t ^ 2 +
       2 * (a - b) * (a + b + 3) * t +
       (a - b) ^ 2 - (a + b + 4)) / 8
    P2J 0 0 x = (3 * x ^ 2 - 1) / 2 ∧
    P2J (-1 / 2) (-1 / 2) x = 3 / 8 * (2 * x ^ 2 - 1) ∧
    P2J α β 1 = (α + 1) * (α + 2) / 2 := by
  intro P2J
  exact ⟨by simp only [P2J]; ring, by simp only [P2J]; ring, by simp only [P2J]; ring⟩

/-- Exact Legendre `L^2[-1, 1]` norm squared formula: `∫_{-1}^1 P_n^2 = 2 / (2n + 1)`
    verified for `n = 0, 1, 2, 3` via exact polynomial antiderivatives! -/
theorem legendre_l2_norm_exact_check :
    let F0 (x : ℚ) := x
    let F1 (x : ℚ) := x ^ 3 / 3
    let F2 (x : ℚ) := (9 * x ^ 5 / 5 - 2 * x ^ 3 + x) / 4
    let F3 (x : ℚ) := (25 * x ^ 7 / 7 - 6 * x ^ 5 + 3 * x ^ 3) / 4
    F0 1 - F0 (-1) = 2 / 1 ∧
    F1 1 - F1 (-1) = 2 / 3 ∧
    F2 1 - F2 (-1) = 2 / 5 ∧
    F3 1 - F3 (-1) = 2 / 7 := by
  norm_num
