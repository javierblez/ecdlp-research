import Mathlib.Tactic

namespace ECDLP.R360J0

/-- Doubled Frobenius traces of the six sextic twists of `y^2 = x^3 + b`
over `F_p` when `4p = t^2 + 3v^2`:
`{±2t, ±(t+3v), ±(t-3v)}`. -/
def doubledTrace (t v : ℤ) : Fin 6 → ℤ :=
  ![2 * t, -(2 * t), t + 3 * v, -(t + 3 * v), t - 3 * v, -(t - 3 * v)]

/-- Actual (undoubled) twist traces as rationals `T_k / 2`. -/
def twistTrace (t v : ℤ) : Fin 6 → ℚ :=
  fun k => (doubledTrace t v k : ℚ) / 2

/-- Twist group orders `#E_k = p + 1 - t_k`, represented over `ℚ`. -/
def twistOrder (t v : ℤ) (p : ℤ) : Fin 6 → ℚ :=
  fun k => (p : ℚ) + 1 - twistTrace t v k

/-- The six doubled twist traces sum to zero. -/
theorem sextic_trace_sum_zero (t v : ℤ) :
    ∑ k : Fin 6, doubledTrace t v k = 0 := by
  simp [Fin.sum_univ_six, doubledTrace]

/-- Sum of squares of the six doubled twist traces equals `48p` when
`4p = t^2 + 3v^2`. -/
theorem sextic_trace_sq_sum (t v p : ℤ) (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    ∑ k : Fin 6, (doubledTrace t v k) ^ 2 = 48 * p := by
  simp [Fin.sum_univ_six, doubledTrace]
  nlinarith [h]

/-- Sum of squares of the six actual traces equals `12p`. -/
theorem sextic_actual_trace_sq_sum (t v p : ℤ)
    (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    ∑ k : Fin 6, (twistTrace t v k) ^ 2 = 12 * p := by
  have hdouble := sextic_trace_sq_sum t v p h
  have hsumQ : (∑ k : Fin 6, ((doubledTrace t v k) ^ 2 : ℚ)) = 48 * p := by
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) hdouble
    simpa using hcast
  calc
    ∑ k : Fin 6, (twistTrace t v k) ^ 2 =
        (1 / 4 : ℚ) * (∑ k : Fin 6, ((doubledTrace t v k) ^ 2 : ℚ)) := by
      simp [twistTrace, Fin.sum_univ_six]
      ring
    _ = 12 * p := by
      rw [hsumQ]
      ring

/-- First sextic-twist norm identity:
`(t + 3v)^2 + 3(t - v)^2 = 4(t^2 + 3v^2)`. -/
theorem sextic_twist1_norm (t v : ℤ) :
    (t + 3 * v) ^ 2 + 3 * (t - v) ^ 2 = 4 * (t ^ 2 + 3 * v ^ 2) := by
  ring

/-- Second sextic-twist norm identity:
`(t - 3v)^2 + 3(t + v)^2 = 4(t^2 + 3v^2)`. -/
theorem sextic_twist2_norm (t v : ℤ) :
    (t - 3 * v) ^ 2 + 3 * (t + v) ^ 2 = 4 * (t ^ 2 + 3 * v ^ 2) := by
  ring

/-- First twist trace satisfies the Hasse-squared bound in doubled form. -/
theorem sextic_twist1_norm_le (t v : ℤ) :
    (t + 3 * v) ^ 2 ≤ 4 * (t ^ 2 + 3 * v ^ 2) := by
  nlinarith [sq_nonneg (t - v)]

/-- Second twist trace satisfies the Hasse-squared bound in doubled form. -/
theorem sextic_twist2_norm_le (t v : ℤ) :
    (t - 3 * v) ^ 2 ≤ 4 * (t ^ 2 + 3 * v ^ 2) := by
  nlinarith [sq_nonneg (t + v)]

/-- All six doubled twist traces satisfy squared Hasse bounds `T_k^2 ≤ 16p`,
i.e. `|t_k| ≤ 2 sqrt(p)`. -/
theorem sextic_hasse_bounds (t v p : ℤ)
    (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    ∀ k : Fin 6, (doubledTrace t v k) ^ 2 ≤ 16 * p := by
  intro k
  have h1 : (t + 3 * v) ^ 2 ≤ 4 * (t ^ 2 + 3 * v ^ 2) := by
    nlinarith [sq_nonneg (t - v)]
  have h2 : (t - 3 * v) ^ 2 ≤ 4 * (t ^ 2 + 3 * v ^ 2) := by
    nlinarith [sq_nonneg (t + v)]
  fin_cases k <;> simp [doubledTrace] <;>
    nlinarith [h, h1, h2, sq_nonneg t, sq_nonneg v]

/-- Sum of the six twist orders is `6(p + 1)`. -/
theorem sextic_order_sum (t v p : ℤ) :
    ∑ k : Fin 6, twistOrder t v p k = 6 * ((p : ℚ) + 1) := by
  simp [Fin.sum_univ_six, twistOrder, twistTrace, doubledTrace]
  ring

/-- Product of the three quadratic-twist-pair order sums equals
`8(p + 1)^3`. -/
theorem sextic_quadratic_pair_product (t v p : ℤ) :
    (twistOrder t v p 0 + twistOrder t v p 1) *
    (twistOrder t v p 2 + twistOrder t v p 3) *
    (twistOrder t v p 4 + twistOrder t v p 5) =
    8 * ((p : ℚ) + 1) ^ 3 := by
  simp [twistOrder, twistTrace, doubledTrace]
  ring

/-- The six doubled traces `{±2t, ±(t+3v), ±(t-3v)}` are pairwise distinct
whenever `t ≠ 0`, `v ≠ 0`, `t ≠ ±v`, and `4p = t^2 + 3v^2` with `p` an odd
prime not equal to `3` (`p % 3 = 1` rules out the excluded `t = ±3v` case,
which would force `p = 3v^2`). -/
theorem sextic_doubled_traces_distinct (t v : ℤ) (p : ℕ)
    (_hp : Nat.Prime p) (hpmod : p % 3 = 1)
    (h4p : 4 * (p : ℤ) = t ^ 2 + 3 * v ^ 2)
    (ht : t ≠ 0) (hv : v ≠ 0) (htv : t ≠ v) (htnv : t ≠ -v) :
    Function.Injective (doubledTrace t v) := by
  have hp_ne3_div : ¬ (3 ∣ p) := by
    intro hdiv
    have h0 : p % 3 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    omega
  have ht3v : t ≠ 3 * v := by
    intro h
    have hp_eq : (p : ℤ) = 3 * v ^ 2 := by
      rw [h] at h4p
      nlinarith [h4p]
    have h3z : (3 : ℤ) ∣ (p : ℤ) := ⟨v ^ 2, hp_eq⟩
    exact hp_ne3_div (by exact_mod_cast h3z)
  have htm3v : t ≠ -3 * v := by
    intro h
    have hp_eq : (p : ℤ) = 3 * v ^ 2 := by
      rw [h] at h4p
      nlinarith [h4p]
    have h3z : (3 : ℤ) ∣ (p : ℤ) := ⟨v ^ 2, hp_eq⟩
    exact hp_ne3_div (by exact_mod_cast h3z)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [doubledTrace] at hij ⊢ <;> omega

/-- Packaged synthesis of the 6-twist Cornacchia invariants, quadratic-pair
product, and pairwise-distinct trace theorem. -/
theorem main (t v : ℤ) (p : ℕ) (_hp : Nat.Prime p) (hpmod : p % 3 = 1)
    (h4p : 4 * (p : ℤ) = t ^ 2 + 3 * v ^ 2)
    (ht : t ≠ 0) (hv : v ≠ 0) (htv : t ≠ v) (htnv : t ≠ -v) :
    (∑ k : Fin 6, doubledTrace t v k = 0) ∧
    (∑ k : Fin 6, (doubledTrace t v k) ^ 2 = 48 * p) ∧
    (∀ k : Fin 6, (doubledTrace t v k) ^ 2 ≤ 16 * p) ∧
    (∑ k : Fin 6, twistOrder t v p k = 6 * ((p : ℚ) + 1)) ∧
    ((twistOrder t v p 0 + twistOrder t v p 1) *
      (twistOrder t v p 2 + twistOrder t v p 3) *
      (twistOrder t v p 4 + twistOrder t v p 5) =
      8 * ((p : ℚ) + 1) ^ 3) ∧
    Function.Injective (doubledTrace t v) := by
  exact ⟨sextic_trace_sum_zero t v,
    sextic_trace_sq_sum t v p h4p,
    sextic_hasse_bounds t v p h4p,
    sextic_order_sum t v p,
    sextic_quadratic_pair_product t v p,
    sextic_doubled_traces_distinct t v p _hp hpmod h4p ht hv htv htnv⟩

end ECDLP.R360J0
