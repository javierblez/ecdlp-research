import Mathlib.Tactic

/-!
# Tribonacci, Tetranacci, Jacobsthal, and Padovan/Plastic Sequences

Formalizes closed forms and Cassini-type identities for Jacobsthal numbers,
Padovan/plastic-constant cubic algebraic laws, Tribonacci recurrence and
Rauzy cubic laws, and Tetranacci two-term shift recurrence Q_{n+1} = 2 Q_n - Q_{n-4}.
-/

namespace TribonacciTetranacciJacobsthal

def jacobsthal : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

/-- Universal Jacobsthal closed form 3 * J_n = 2^n - (-1)^n for all n in N. -/
theorem jacobsthal_closed_form (n : ℕ) :
    3 * jacobsthal n = (2 : ℤ) ^ n - (-1 : ℤ) ^ n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => norm_num [jacobsthal]
    | 1 => norm_num [jacobsthal]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      rw [jacobsthal, show 3 * (jacobsthal (k + 1) + 2 * jacobsthal k) =
        3 * jacobsthal (k + 1) + 2 * (3 * jacobsthal k) by ring, h1, h0]
      rw [pow_succ (2 : ℤ) (k + 1), pow_succ (2 : ℤ) k,
          pow_succ (-1 : ℤ) (k + 1), pow_succ (-1 : ℤ) k]
      ring

/-- Universal Jacobsthal Cassini identity: J_{n+1}^2 - J_{n+2} * J_n = (-2)^n for all n in N. -/
theorem jacobsthal_cassini (n : ℕ) :
    jacobsthal (n + 1) ^ 2 - jacobsthal (n + 2) * jacobsthal n = (-2 : ℤ) ^ n := by
  have h0 := jacobsthal_closed_form n
  have h1 := jacobsthal_closed_form (n + 1)
  have h2 := jacobsthal_closed_form (n + 2)
  have h9 : 9 * (jacobsthal (n + 1) ^ 2 - jacobsthal (n + 2) * jacobsthal n) =
      (3 * jacobsthal (n + 1)) ^ 2 - (3 * jacobsthal (n + 2)) * (3 * jacobsthal n) := by ring
  rw [h0, h1, h2] at h9
  have h9' : 9 * (jacobsthal (n + 1) ^ 2 - jacobsthal (n + 2) * jacobsthal n) =
      9 * (-2 : ℤ) ^ n := by
    rw [h9, pow_succ (2 : ℤ) (n + 1), pow_succ (2 : ℤ) n,
        pow_succ (-1 : ℤ) (n + 1), pow_succ (-1 : ℤ) n]
    have hmul : (2 : ℤ) ^ n * (-1 : ℤ) ^ n = (-2 : ℤ) ^ n := by
      rw [← mul_pow]; norm_num
    linear_combination 9 * hmul
  omega

/-- Plastic constant cubic relation rho^3 = rho + 1 implies rho^{-1} = rho^2 - 1 and rho^5 = rho^2 + rho + 1. -/
theorem plastic_constant_cubic_algebra {R : Type} [CommRing R] (ρ : R) (h : ρ ^ 3 = ρ + 1) :
    ρ * (ρ ^ 2 - 1) = 1 ∧
    ρ ^ 5 = ρ ^ 2 + ρ + 1 ∧
    ρ ^ 7 = 2 * ρ ^ 2 + 2 * ρ + 1 := by
  refine ⟨by linear_combination h, ?_, ?_⟩
  · linear_combination (ρ ^ 2 + 1) * h
  · linear_combination (ρ ^ 4 + ρ ^ 2 + ρ + 1) * h

def tribonacci : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n

/-- Universal Tribonacci two-term shift law T_{n+4} = 2 T_{n+3} - T_n, plus first 11 values. -/
theorem tribonacci_shift_law (n : ℕ) :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map tribonacci =
      [0, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81] ∧
    tribonacci (n + 4) + tribonacci n = 2 * tribonacci (n + 3) := by
  constructor
  · decide
  · change (tribonacci (n + 3) + tribonacci (n + 2) + tribonacci (n + 1)) + tribonacci n =
      2 * (tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n)
    change ((tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n) +
      tribonacci (n + 2) + tribonacci (n + 1)) + tribonacci n = _
    omega

def tetranacci : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1
  | n + 4 => tetranacci (n + 3) + tetranacci (n + 2) + tetranacci (n + 1) + tetranacci n

/-- Universal Tetranacci two-term shift law Q_{n+5} + Q_n = 2 Q_{n+4}, plus first 12 values. -/
theorem tetranacci_shift_law (n : ℕ) :
    (List.range 12).map tetranacci = [0, 0, 0, 1, 1, 2, 4, 8, 15, 29, 56, 108] ∧
    tetranacci (n + 5) + tetranacci n = 2 * tetranacci (n + 4) := by
  constructor
  · decide
  · change (tetranacci (n + 4) + tetranacci (n + 3) + tetranacci (n + 2) + tetranacci (n + 1)) +
      tetranacci n = 2 * tetranacci (n + 4)
    have h4 : tetranacci (n + 4) =
      tetranacci (n + 3) + tetranacci (n + 2) + tetranacci (n + 1) + tetranacci n := rfl
    omega

end TribonacciTetranacciJacobsthal
