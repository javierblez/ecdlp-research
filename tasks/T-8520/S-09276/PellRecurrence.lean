import Mathlib.Tactic

namespace PellRecurrence

/-- Coupled Pell sequence `(x_n, y_n)` over `ℤ` defined by
    `(x_0, y_0) = (1, 0)` and `(x_{n+1}, y_{n+1}) = (x_n + 2 y_n, x_n + y_n)`. -/
def pellPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := pellPair n
    (p.1 + 2 * p.2, p.1 + p.2)

/-- First coordinate `x_n` of the Pell sequence over `ℤ`. -/
def pellX (n : ℕ) : ℤ := (pellPair n).1

/-- Second coordinate `y_n` of the Pell sequence over `ℤ`. -/
def pellY (n : ℕ) : ℤ := (pellPair n).2

theorem pellX_zero : pellX 0 = 1 := rfl

theorem pellY_zero : pellY 0 = 0 := rfl

theorem pellX_succ (n : ℕ) : pellX (n + 1) = pellX n + 2 * pellY n := rfl

theorem pellY_succ (n : ℕ) : pellY (n + 1) = pellX n + pellY n := rfl

/-- Norm preservation identity: `x_n^2 - 2 y_n^2 = (-1)^n` for all `n : ℕ`. -/
theorem pell_norm (n : ℕ) :
    pellX n ^ 2 - 2 * pellY n ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero =>
    simp [pellX_zero, pellY_zero]
  | succ n ih =>
    rw [pellX_succ, pellY_succ]
    calc
      (pellX n + 2 * pellY n) ^ 2 - 2 * (pellX n + pellY n) ^ 2
          = -(pellX n ^ 2 - 2 * pellY n ^ 2) := by ring
      _ = -((-1 : ℤ) ^ n) := by rw [ih]
      _ = (-1 : ℤ) ^ n * (-1) := by ring
      _ = (-1 : ℤ) ^ (n + 1) := (pow_succ (-1 : ℤ) n).symm

/-- Simultaneous addition laws for the Pell sequence over `ℤ`:
    `x_{m+n} = x_m x_n + 2 y_m y_n` and `y_{m+n} = x_m y_n + y_m x_n`. -/
theorem pell_add (m n : ℕ) :
    pellX (m + n) = pellX m * pellX n + 2 * pellY m * pellY n ∧
    pellY (m + n) = pellX m * pellY n + pellY m * pellX n := by
  induction n with
  | zero =>
    constructor
    · simp [pellX_zero, pellY_zero]
    · simp [pellX_zero, pellY_zero]
  | succ n ih =>
    rcases ih with ⟨ihx, ihy⟩
    constructor
    · rw [← Nat.add_assoc, pellX_succ, ihx, ihy, pellX_succ, pellY_succ]
      ring
    · rw [← Nat.add_assoc, pellY_succ, ihx, ihy, pellX_succ, pellY_succ]
      ring

/-- First-coordinate addition law: `x_{m+n} = x_m x_n + 2 y_m y_n`. -/
theorem pellX_add (m n : ℕ) :
    pellX (m + n) = pellX m * pellX n + 2 * pellY m * pellY n :=
  (pell_add m n).1

/-- Second-coordinate addition law: `y_{m+n} = x_m y_n + y_m x_n`. -/
theorem pellY_add (m n : ℕ) :
    pellY (m + n) = pellX m * pellY n + pellY m * pellX n :=
  (pell_add m n).2

/-- Determinant identity: `x_n y_{n+1} - x_{n+1} y_n = (-1)^n` for all `n : ℕ`. -/
theorem pell_det (n : ℕ) :
    pellX n * pellY (n + 1) - pellX (n + 1) * pellY n = (-1 : ℤ) ^ n := by
  rw [pellX_succ, pellY_succ]
  calc
    pellX n * (pellX n + pellY n) - (pellX n + 2 * pellY n) * pellY n
        = pellX n ^ 2 - 2 * pellY n ^ 2 := by ring
    _ = (-1 : ℤ) ^ n := pell_norm n

/-- Generalized determinant (d'Ocagne-type) identity:
    `x_m y_{m+n} - x_{m+n} y_m = (-1)^m y_n` for all `m, n : ℕ`. -/
theorem pell_det_general (m n : ℕ) :
    pellX m * pellY (m + n) - pellX (m + n) * pellY m = (-1 : ℤ) ^ m * pellY n := by
  rw [pellX_add, pellY_add]
  calc
    pellX m * (pellX m * pellY n + pellY m * pellX n) -
        (pellX m * pellX n + 2 * pellY m * pellY n) * pellY m
        = (pellX m ^ 2 - 2 * pellY m ^ 2) * pellY n := by ring
    _ = (-1 : ℤ) ^ m * pellY n := by rw [pell_norm m]

/-- Simultaneous doubling laws for the Pell sequence over `ℤ`. -/
theorem pell_double (n : ℕ) :
    pellX (2 * n) = pellX n ^ 2 + 2 * pellY n ^ 2 ∧
    pellY (2 * n) = 2 * pellX n * pellY n := by
  rw [two_mul]
  rcases pell_add n n with ⟨hx, hy⟩
  constructor
  · rw [hx]; ring
  · rw [hy]; ring

/-- Positive Pell norm identity for even indices: `x_{2n}^2 - 2 y_{2n}^2 = 1`. -/
theorem pell_even_norm (n : ℕ) :
    pellX (2 * n) ^ 2 - 2 * pellY (2 * n) ^ 2 = 1 := by
  rw [pell_norm, pow_mul]
  norm_num

end PellRecurrence
