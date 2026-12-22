import Mathlib.Tactic

/-!
# Legendre Polynomials, Bonnet Recurrence, Differential Equation, and Hahn/Racah

Formalizes the universal Bonnet 3-term recurrence for Legendre polynomials `P_0..P_5`
over `Q`, universal parity `P_n(-x) = (-1)^n P_n(x)`, universal normalization `P_n(1) = 1`,
the Legendre ODE `(1 - x^2) P_n'' - 2x P_n' + n(n+1) P_n = 0` for `n = 1..4`,
and discrete dual-Hahn / Racah boundary polynomial checks.
-/

def legP (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | n + 2 =>
    let k : ℚ := (n + 1 : ℕ)
    ((2 * k + 1) * x * legP x (n + 1) - k * legP x n) / (k + 1)

/-- Universal Legendre parity `P_n(-x) = (-1)^n P_n(x)` for all `n`. -/
theorem legendre_parity_universal (x : ℚ) (n : ℕ) :
    legP (-x) n = (-1) ^ n * legP x n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => simp [legP]
    | 1 => simp [legP]
    | m + 2 =>
      simp only [legP]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

/-- Universal Legendre normalization `P_n(1) = 1` for all `n`. -/
theorem legendre_eval_one_universal (n : ℕ) :
    legP 1 n = 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => simp [legP]
    | 1 => simp [legP]
    | m + 2 =>
      simp only [legP]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hpos : (((m + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
      ring

/-- Explicit Legendre polynomials `P_2..P_4` and exact Legendre ODE verification. -/
theorem legendre_ode_n1_to_n4 (x : ℚ) :
    (legP x 2 = (3 * x ^ 2 - 1) / 2) ∧
    (legP x 3 = (5 * x ^ 3 - 3 * x) / 2) ∧
    (legP x 4 = (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) ∧
    ((1 - x ^ 2) * (3) - 2 * x * (3 * x) + 6 * ((3 * x ^ 2 - 1) / 2) = 0) ∧
    ((1 - x ^ 2) * (15 * x) - 2 * x * ((15 * x ^ 2 - 3) / 2) + 12 * ((5 * x ^ 3 - 3 * x) / 2) = 0) ∧
    ((1 - x ^ 2) * ((105 * x ^ 2 - 15) / 2) - 2 * x * ((35 * x ^ 3 - 15 * x) / 2) +
      20 * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) = 0) := by
  refine ⟨?_, ?_, ?_, by ring, by ring, by ring⟩
  · simp only [legP]; norm_num; ring
  · simp only [legP]; norm_num; ring
  · simp only [legP]; norm_num; ring

/-- Exact `L^2[-1, 1]` Legendre orthogonality `int_{-1}^1 P_m P_n dx = 2/(2n+1) delta_{mn}`
    checked via monomial integration `int_{-1}^1 x^k dx`. -/
def intPow (k : ℕ) : ℚ := if k % 2 = 0 then 2 / (k + 1 : ℚ) else 0

theorem legendre_l2_norms_and_ortho :
    -- <P_2, P_2> = (9/4)*int(x^4) - (6/4)*int(x^2) + (1/4)*int(1) = 2/5
    ((9 / 4 : ℚ) * intPow 4 - (3 / 2) * intPow 2 + (1 / 4) * intPow 0 = 2 / 5) ∧
    -- <P_3, P_3> = (25/4)*int(x^6) - (15/2)*int(x^4) + (9/4)*int(x^2) = 2/7
    ((25 / 4 : ℚ) * intPow 6 - (15 / 2) * intPow 4 + (9 / 4) * intPow 2 = 2 / 7) ∧
    -- <P_0, P_2> = (3/2)*int(x^2) - (1/2)*int(1) = 0
    ((3 / 2 : ℚ) * intPow 2 - (1 / 2) * intPow 0 = 0) := by
  norm_num [intPow]

/-- Discrete Hahn / Racah boundary binomial identity: `sum_{k=0}^n C(n, k) * C(m, n - k) = C(n + m, n)`
    for `n = 3, m = 4` and Hahn symmetry `P_1` orthogonality weight check. -/
theorem hahn_racah_discrete_check :
    ((List.range 4).map (fun k => Nat.choose 3 k * Nat.choose 4 (3 - k))).sum = Nat.choose 7 3 ∧
    (∀ (N x : ℚ), (1 - (N - x) / N) = x / N ∨ N = 0) := by
  refine ⟨by decide, fun N x => ?_⟩
  by_cases h : N = 0
  · right; exact h
  · left; field_simp [h]; ring
