import Mathlib.Tactic

/-!
# Bessel-Clifford Recurrence, Newton-Cotes Rules, and Hurwitz Stability Criterion

Formalizes the truncated Bessel-Clifford differential-difference recurrence,
exact polynomial accuracy of Simpson 3/8 (degree 3) and Boole's rule (degree 5),
and the Routh-Hurwitz cubic and quartic stability factorization identities.
-/

/-- Bessel-Clifford series `C_n(x) = sum_{k>=0} (-x)^k / (k! * (n+k)!)` truncated at
    degree 2 satisfies the exact recurrence `-x * C_{n+2}(x) + (n + 1) * C_{n+1}(x) = C_n(x)`
    at orders `x^0, x^1, x^2` for every `n : ℕ`. -/
theorem bessel_clifford_recurrence_deg2 {K : Type} [Field K] [CharZero K] (n : ℕ) (_x : K) :
    let c0 (m : ℕ) : K := 1 / (Nat.factorial m : K)
    let c1 (m : ℕ) : K := -1 / ((Nat.factorial (m + 1) : K))
    let c2 (m : ℕ) : K := 1 / (2 * (Nat.factorial (m + 2) : K))
    ((n : K) + 1) * c0 (n + 1) = c0 n ∧
    -c0 (n + 2) + ((n : K) + 1) * c1 (n + 1) = c1 n ∧
    -c1 (n + 2) + ((n : K) + 1) * c2 (n + 1) = c2 n := by
  intro c0 c1 c2
  have hf0 : (Nat.factorial n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hf1 : (Nat.factorial (n + 1) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hf2 : (Nat.factorial (n + 2) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 2))
  have hf3 : (Nat.factorial (n + 3) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 3))
  have hs1 : (Nat.factorial (n + 1) : K) = ((n : K) + 1) * (Nat.factorial n : K) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hs2 : (Nat.factorial (n + 2) : K) = ((n : K) + 2) * (Nat.factorial (n + 1) : K) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hs3 : (Nat.factorial (n + 3) : K) = ((n : K) + 3) * (Nat.factorial (n + 2) : K) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hn1 : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have hn3 : (n : K) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 2)
  refine ⟨?_, ?_, ?_⟩
  · simp only [c0, hs1]; field_simp [hf0, hn1]
  · simp only [c0, c1, hs2]; field_simp [hf1, hn2]; ring
  · simp only [c1, c2, hs3]; field_simp [hf2, hn3]; ring

/-- Boole's 5-point closed Newton-Cotes rule on `[0, 4]` with weights
    `(2/45) * (7, 32, 12, 32, 7)` integrates every monomial `1, x, x^2, x^3, x^4, x^5`
    exactly (degree-5 precision). -/
theorem newton_cotes_boole_degree5 :
    let boole (k : ℕ) : ℚ :=
      (2 / 45) * (7 * 0 ^ k + 32 * 1 ^ k + 12 * 2 ^ k + 32 * 3 ^ k + 7 * 4 ^ k)
    boole 0 = 4 ^ 1 / 1 ∧
    boole 1 = 4 ^ 2 / 2 ∧
    boole 2 = 4 ^ 3 / 3 ∧
    boole 3 = 4 ^ 4 / 4 ∧
    boole 4 = 4 ^ 5 / 5 ∧
    boole 5 = 4 ^ 6 / 6 := by
  norm_num

/-- Simpson's 3/8 Newton-Cotes rule on `[0, 3]` with weights `(3/8) * (1, 3, 3, 1)`
    integrates every monomial `1, x, x^2, x^3` exactly (cubic precision). -/
theorem newton_cotes_simpson_38_degree3 :
    let s38 (k : ℕ) : ℚ :=
      (3 / 8) * (1 * 0 ^ k + 3 * 1 ^ k + 3 * 2 ^ k + 1 * 3 ^ k)
    s38 0 = 3 ^ 1 / 1 ∧
    s38 1 = 3 ^ 2 / 2 ∧
    s38 2 = 3 ^ 3 / 3 ∧
    s38 3 = 3 ^ 4 / 4 := by
  norm_num

/-- Hurwitz cubic stability criterion: for `(s + r1)(s + r2)(s + r3) = s^3 + a2 s^2 + a1 s + a0`
    with positive roots `r1, r2, r3 > 0`, all coefficients are positive and the exact
    Hurwitz determinant factors as `a1 * a2 - a0 = (r1 + r2)(r2 + r3)(r3 + r1) > 0`. -/
theorem hurwitz_cubic_stability_criterion {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 r3 : K) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) :
    let a2 := r1 + r2 + r3
    let a1 := r1 * r2 + r2 * r3 + r3 * r1
    let a0 := r1 * r2 * r3
    0 < a2 ∧ 0 < a1 ∧ 0 < a0 ∧
    a1 * a2 - a0 = (r1 + r2) * (r2 + r3) * (r3 + r1) ∧
    a0 < a1 * a2 := by
  intro a2 a1 a0
  have hfac : a1 * a2 - a0 = (r1 + r2) * (r2 + r3) * (r3 + r1) := by
    simp only [a2, a1, a0]; ring
  have hpos : 0 < (r1 + r2) * (r2 + r3) * (r3 + r1) := by positivity
  refine ⟨by positivity, by positivity, by positivity, hfac, by linarith⟩

/-- Hurwitz quartic necessary determinant `a3 * a2 - a1 > 0` for
    `(s + r1)(s + r2)(s + r3)(s + r4)` with all `r_i > 0`. -/
theorem hurwitz_quartic_first_determinant {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 r3 r4 : K) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (h4 : 0 < r4) :
    let a3 := r1 + r2 + r3 + r4
    let a2 := r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4
    let a1 := r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4
    0 < a3 * a2 - a1 := by
  intro a3 a2 a1
  have hpos : 0 < (r1 + r2) * (r1 + r3) * (r2 + r3) +
      r4 * ((r1 + r2 + r3) * (r1 + r2 + r3 + r4)) := by positivity
  have hsimple : a3 * a2 - a1 =
      (r1 + r2) * (r1 + r3) * (r2 + r3) +
      r4 * ((r1 + r2 + r3) * (r1 + r2 + r3 + r4)) := by
    simp only [a3, a2, a1]; ring
  linarith
