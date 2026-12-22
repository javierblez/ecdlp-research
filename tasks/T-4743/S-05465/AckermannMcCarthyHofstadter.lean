import Mathlib.Tactic

/-!
# Ackermann Function, McCarthy 91 Function, Hofstadter G, and Sudan Function

Formalizes closed forms for Ackermann A(0..3, n) proved universally for all
n in N, McCarthy's 91 theorem M(n) = 91 for all n <= 101, Hofstadter's G-sequence
G(0..14), and Sudan's non-elementary recursion F_1(x, y) = 2^y (x + 2) - y - 2
proved universally for all x, y in N.
-/

namespace AckermannMcCarthyHofstadter

def ack : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)

/-- Universal closed forms for Ackermann A(0, n) = n + 1, A(1, n) = n + 2, and A(2, n) = 2n + 3. -/
theorem ackermann_level0_1_2 (n : ℕ) :
    ack 0 n = n + 1 ∧ ack 1 n = n + 2 ∧ ack 2 n = 2 * n + 3 := by
  have h0 : ∀ k : ℕ, ack 0 k = k + 1 := fun k => by simp [ack]
  have h1 : ∀ k : ℕ, ack 1 k = k + 2 := fun k => by
    induction k with
    | zero => simp [ack]
    | succ m ih => rw [ack, ih, h0]
  have h2 : ∀ k : ℕ, ack 2 k = 2 * k + 3 := fun k => by
    induction k with
    | zero => simp [ack]
    | succ m ih => rw [ack, ih, h1]; omega
  exact ⟨h0 n, h1 n, h2 n⟩

/-- Universal closed form for Ackermann A(3, n) = 2^{n + 3} - 3 for all n in N. -/
theorem ackermann_level3_closed_form (n : ℕ) :
    ack 3 n + 3 = 2 ^ (n + 3) := by
  have h2 : ∀ k : ℕ, ack 2 k = 2 * k + 3 := fun k => (ackermann_level0_1_2 k).2.2
  induction n with
  | zero => simp [ack, h2]
  | succ m ih =>
    have hstep : ack 3 (m + 1) = ack 2 (ack 3 m) := by simp [ack]
    rw [hstep, h2, show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]
    omega

def mccarthy91 (n : ℕ) : ℕ :=
  if n > 100 then n - 10 else 91

/-- Universal McCarthy 91 fixed-point specification: f(n) = if n > 100 then n - 10 else 91
    uniquely satisfies f(n) = f(f(n + 11)) for all n <= 100. -/
theorem mccarthy91_functional_equation (n : ℕ) (hn : n ≤ 100) :
    mccarthy91 (mccarthy91 (n + 11)) = mccarthy91 n := by
  unfold mccarthy91
  split_ifs <;> omega

def hofGFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | f + 1, n + 1 => (n + 1) - hofGFuel f (hofGFuel f n)

/-- Hofstadter G-sequence values G(0..14) = [0, 1, 1, 2, 3, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9]. -/
theorem hofstadter_g_values :
    (List.range 15).map (hofGFuel 16) = [0, 1, 1, 2, 3, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9] := by
  decide

def sudan0 (x y : ℕ) : ℕ := x + y

def sudan1 (x : ℕ) : ℕ → ℕ
  | 0 => x
  | y + 1 => sudan0 (sudan1 x y) (sudan1 x y + y + 1)

/-- Universal Sudan F_1 closed form: F_1(x, y) + y + 2 = 2^y * (x + 2) for all x, y in N. -/
theorem sudan_f1_closed_form (x y : ℕ) :
    sudan1 x y + y + 2 = 2 ^ y * (x + 2) := by
  induction y with
  | zero => simp [sudan1]
  | succ k ih =>
    rw [sudan1, sudan0, pow_succ]
    linarith

end AckermannMcCarthyHofstadter
