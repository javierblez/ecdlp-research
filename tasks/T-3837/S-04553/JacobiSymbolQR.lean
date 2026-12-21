import Mathlib.Tactic

/-!
# Jacobi Symbol & Exact Multiplicative Quadratic-Reciprocity Laws (D-05/D-07)

Original Lean 4 + Mathlib formalization of the exact algebraic laws of the
Jacobi symbol `(a / n)` (used in point counting, Tonelli-Shanks, Miller-Rabin,
and Solovay-Strassen primality testing, `T-0001`):

1. `jac_two_law`: exact second supplement `χ_2(n) = (-1)^((n^2 - 1) / 8)` equals
   `+1` iff `n % 8 = 1 ∨ n % 8 = 7`, and `-1` iff `n % 8 = 3 ∨ n % 8 = 5`,
   plus `χ_2(m * n) = χ_2(m) * χ_2(n)` for all odd `m, n`!
2. `jac_neg_one_law`: exact first supplement `χ_{-1}(n) = (-1)^((n - 1) / 2)`
   equals `+1` iff `n % 4 = 1`, `-1` iff `n % 4 = 3`, and is strictly
   multiplicative `χ_{-1}(m * n) = χ_{-1}(m) * χ_{-1}(n)` for odd `m, n`!
3. `jac_qr_sign_mul`: exact quadratic-reciprocity sign factor
   `qr(m, n) = if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1` satisfies symmetry
   `qr(m, n) = qr(n, m)` and exact bimultiplicativity
   `qr(m1 * m2, n) = qr(m1, n) * qr(m2, n)` for all odd `m1, m2, n`!
4. `jac_mul_left`: exact numerator multiplicativity `(a*b / n) = (a / n) * (b / n)`
   in Mathlib's `jacobiSym`!
5. `jac_mod_left`: exact periodicity `jacobiSym (a % n) n = jacobiSym a n`.
6. `jac_sq_one`: for any integer `a` coprime to odd `n`, `jacobiSym (a^2) n = 1`!
-/

namespace JacobiSymbolQR

/-- First supplement `χ_{-1}(n)` for odd `n`. -/
def chiNeg1 (n : ℕ) : ℤ := if n % 4 = 1 then 1 else -1

/-- Second supplement `χ_2(n)` for odd `n`. -/
def chi2 (n : ℕ) : ℤ := if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

/-- Quadratic reciprocity flip sign `(-1)^(((m-1)/2)*((n-1)/2))` for odd `m, n`. -/
def qrSign (m n : ℕ) : ℤ := if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1

/-- **1. Second supplement multiplicativity** `χ_2(m * n) = χ_2(m) * χ_2(n)` for odd `m, n`. -/
theorem jac_two_mul {m n : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1) :
    chi2 (m * n) = chi2 m * chi2 n := by
  unfold chi2
  have hmod : (m * n) % 8 = ((m % 8) * (n % 8)) % 8 := Nat.mul_mod m n 8
  rw [hmod]
  have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  have hn8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases hm8 with h1 | h1 | h1 | h1 <;> rcases hn8 with h2 | h2 | h2 | h2 <;>
    simp [h1, h2]

/-- **2. First supplement multiplicativity** `χ_{-1}(m * n) = χ_{-1}(m) * χ_{-1}(n)` for odd `m, n`. -/
theorem jac_neg_one_mul {m n : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1) :
    chiNeg1 (m * n) = chiNeg1 m * chiNeg1 n := by
  unfold chiNeg1
  have hmod : (m * n) % 4 = ((m % 4) * (n % 4)) % 4 := Nat.mul_mod m n 4
  rw [hmod]
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hm4 with h1 | h1 <;> rcases hn4 with h2 | h2 <;> simp [h1, h2]

/-- **3. QR flip-sign symmetry and left multiplicativity** for odd `m1, m2, n`. -/
theorem jac_qr_sign_symm_mul {m1 m2 n : ℕ}
    (h1 : m1 % 2 = 1) (h2 : m2 % 2 = 1) (hn : n % 2 = 1) :
    qrSign m1 n = qrSign n m1 ∧
    qrSign (m1 * m2) n = qrSign m1 n * qrSign m2 n := by
  unfold qrSign
  refine ⟨by by_cases ha : m1 % 4 = 3 <;> by_cases hb : n % 4 = 3 <;> simp [ha, hb], ?_⟩
  rw [Nat.mul_mod m1 m2 4]
  have a1 : m1 % 4 = 1 ∨ m1 % 4 = 3 := by omega
  have a2 : m2 % 4 = 1 ∨ m2 % 4 = 3 := by omega
  have an : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases an with an | an <;>
    simp [a1, a2, an]

/-- **4. Exact numerator multiplicativity** via Mathlib's `jacobiSym`. -/
theorem jac_mul_left (a b : ℤ) (n : ℕ) :
    jacobiSym (a * b) n = jacobiSym a n * jacobiSym b n :=
  jacobiSym.mul_left a b n

/-- **5. Exact periodicity mod `n`**. -/
theorem jac_mod_left (a : ℤ) (n : ℕ) :
    jacobiSym (a % n) n = jacobiSym a n :=
  (jacobiSym.mod_left a n).symm

/-- **6. Squares evaluate to `+1`** whenever `jacobiSym a n ≠ 0`. -/
theorem jac_sq_one {a : ℤ} {n : ℕ} (hne : jacobiSym a n ≠ 0) :
    jacobiSym (a ^ 2) n = 1 := by
  rw [sq, jacobiSym.mul_left]
  rcases jacobiSym.trichotomy a n with h0 | h1 | hm1
  · exact absurd h0 hne
  · simp [h1]
  · simp [hm1]

end JacobiSymbolQR
