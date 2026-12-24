import Mathlib.Tactic

/-!
# Proposal companion: dual-number arithmetic, ring laws, and power rule

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for dual numbers
`a + b*ε` with `ε^2 = 0` over a commutative ring `R`.
-/

namespace ECDLP.DualAlgebra

/-- Multiplication of dual numbers `(a + bε)(c + dε) = ac + (ad+bc)ε`. -/
def dualMul {R : Type*} [CommRing R] (p q : R × R) : R × R :=
  (p.1 * q.1, p.1 * q.2 + p.2 * q.1)

/-- Dual number `(1,0)` (the unit `1 + 0ε`). -/
def dualOne {R : Type*} [CommRing R] : R × R := (1, 0)

/-- Power of a dual number under `dualMul`. -/
def dualPow {R : Type*} [CommRing R] (p : R × R) : ℕ → R × R
  | 0 => dualOne
  | n + 1 => dualMul (dualPow p n) p

/-- Product law for dual multiplication. -/
theorem dualMul_comm {R : Type*} [CommRing R] (p q : R × R) :
    dualMul p q = dualMul q p := by
  apply Prod.ext <;> dsimp only [dualMul] <;> ring

/-- Associativity law for dual multiplication. -/
theorem dualMul_assoc {R : Type*} [CommRing R] (p q r : R × R) :
    dualMul (dualMul p q) r = dualMul p (dualMul q r) := by
  apply Prod.ext <;> dsimp only [dualMul] <;> ring

/-- Identity law for dual multiplication. -/
theorem dualMul_one_left {R : Type*} [CommRing R] (p : R × R) :
    dualMul dualOne p = p := by
  apply Prod.ext <;> dsimp only [dualMul, dualOne] <;> ring

/-- Right identity law for dual multiplication. -/
theorem dualMul_one_right {R : Type*} [CommRing R] (p : R × R) :
    dualMul p dualOne = p := by
  apply Prod.ext <;> dsimp only [dualMul, dualOne] <;> ring

/-- **Power rule:** for every `n : ℕ` and every dual number `a + bε`,
`(a + bε)^n = a^n + (n * a^(n-1) * b) ε`. -/
theorem dualPow_eq {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    dualPow (a, b) n = (a ^ n, (n : R) * a ^ (n - 1) * b) := by
  induction n with
  | zero =>
    simp [dualPow, dualOne]
  | succ n ih =>
    rw [dualPow, ih]
    apply Prod.ext
    · dsimp only [dualMul]
      rw [pow_succ]
    · dsimp only [dualMul]
      by_cases hn : n = 0
      · subst hn
        simp
      · have hpow' : a ^ (n - 1) * a = a ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))]
        have hcast : ((n + 1 : ℕ) : R) = (n : R) + 1 := by push_cast; ring
        simp only [Nat.add_sub_cancel]
        rw [hcast]
        linear_combination (n : R) * b * hpow'

/-- Differentiate a polynomial evaluated on a dual number: for any `n`, the
second component of `(a + bε)^n` is the formal derivative coefficient
`n * a^(n-1) * b`. -/
theorem dualPow_second_coeff {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (dualPow (a, b) n).2 = (n : R) * a ^ (n - 1) * b := by
  rw [dualPow_eq]

end ECDLP.DualAlgebra
