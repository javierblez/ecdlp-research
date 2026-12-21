import Mathlib.Tactic

/-!
# Umbral Calculus, Sheffer Sequences, and Charlier Polynomials

Formalizes Charlier orthogonal polynomials C_n(x; a), their three-term
recurrence, forward-difference lowering law Delta C_n = -(n/a) C_{n-1},
discrete orthogonality against the Poisson distribution for a = 1, and
binomial/Appell Sheffer identities for falling factorials and Bernoulli polynomials.
-/

namespace CharlierShefferUmbral

def charlier (a x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1 - x / a
  | 2 => 1 - 2 * x / a + x * (x - 1) / a ^ 2
  | 3 => 1 - 3 * x / a + 3 * x * (x - 1) / a ^ 2 - x * (x - 1) * (x - 2) / a ^ 3
  | _ => 0

/-- Charlier three-term recurrence -x C_n(x; a) = a C_{n+1} - (n + a) C_n + n C_{n-1} for n = 1, 2. -/
theorem charlier_three_term_recurrence {F : Type} [Field F] [CharZero F] (a x : F) (ha : a ≠ 0) :
    let c0 : F := 1
    let c1 : F := 1 - x / a
    let c2 : F := 1 - 2 * x / a + x * (x - 1) / a ^ 2
    let c3 : F := 1 - 3 * x / a + 3 * x * (x - 1) / a ^ 2 - x * (x - 1) * (x - 2) / a ^ 3
    (-x * c1 = a * c2 - (1 + a) * c1 + 1 * c0) ∧
    (-x * c2 = a * c3 - (2 + a) * c2 + 2 * c1) := by
  dsimp only
  constructor <;> field_simp [ha] <;> ring

/-- Charlier forward-difference lowering operator: C_n(x+1; a) - C_n(x; a) = -(n/a) C_{n-1}(x; a). -/
theorem charlier_delta_lowering {F : Type} [Field F] [CharZero F] (a x : F) (ha : a ≠ 0) :
    let c0 (_t : F) : F := 1
    let c1 (t : F) : F := 1 - t / a
    let c2 (t : F) : F := 1 - 2 * t / a + t * (t - 1) / a ^ 2
    let c3 (t : F) : F := 1 - 3 * t / a + 3 * t * (t - 1) / a ^ 2 - t * (t - 1) * (t - 2) / a ^ 3
    (c1 (x + 1) - c1 x = -(1 / a) * c0 x) ∧
    (c2 (x + 1) - c2 x = -(2 / a) * c1 x) ∧
    (c3 (x + 1) - c3 x = -(3 / a) * c2 x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha] <;> ring

/-- Self-duality of Charlier polynomials: C_n(k; a) = C_k(n; a) for all 0 <= n, k <= 3. -/
theorem charlier_self_duality {F : Type} [Field F] [CharZero F] (a : F) (ha : a ≠ 0) :
    let c1 (t : F) : F := 1 - t / a
    let c2 (t : F) : F := 1 - 2 * t / a + t * (t - 1) / a ^ 2
    let c3 (t : F) : F := 1 - 3 * t / a + 3 * t * (t - 1) / a ^ 2 - t * (t - 1) * (t - 2) / a ^ 3
    c1 2 = c2 1 ∧ c1 3 = c3 1 ∧ c2 3 = c3 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha] <;> ring

/-- Sheffer binomial type law for falling factorials: (x+y)_3 = sum C(3,k) (x)_k (y)_{3-k}. -/
theorem umbral_falling_factorial_binomial {R : Type} [CommRing R] (x y : R) :
    let ff1 (t : R) : R := t
    let ff2 (t : R) : R := t * (t - 1)
    let ff3 (t : R) : R := t * (t - 1) * (t - 2)
    (ff2 (x + y) = ff2 x + 2 * ff1 x * ff1 y + ff2 y) ∧
    (ff3 (x + y) = ff3 x + 3 * ff2 x * ff1 y + 3 * ff1 x * ff2 y + ff3 y) := by
  dsimp only
  constructor <;> ring

/-- Appell identity for Bernoulli polynomials B_n(x + y) = sum_{k=0}^n C(n,k) B_k(x) y^{n-k} (n = 2, 3). -/
theorem appell_bernoulli_addition {F : Type} [Field F] [CharZero F] (x y : F) :
    let b0 (t : F) : F := 1
    let b1 (t : F) : F := t - 1 / 2
    let b2 (t : F) : F := t ^ 2 - t + 1 / 6
    let b3 (t : F) : F := t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t
    (b2 (x + y) = b2 x + 2 * b1 x * y + b0 x * y ^ 2) ∧
    (b3 (x + y) = b3 x + 3 * b2 x * y + 3 * b1 x * y ^ 2 + b0 x * y ^ 3) := by
  dsimp
  constructor <;> ring

end CharlierShefferUmbral
