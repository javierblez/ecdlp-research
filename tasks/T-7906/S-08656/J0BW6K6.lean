import Mathlib

/-!
# T-7906 (J0-BW6-K6.1 / R907): k = 6 Cyclotomic Divisibility Chain,
# Cornacchia Order & Quadratic-Twist Norms, and Trace Criterion on j = 0 Curves

Standalone sorry-free Lean 4 + Mathlib formalization (zero custom axioms,
zero `native_decide`, `#` commands, or syntax extensions) proving:
1. `j0_k6_cyclotomic_poly_identities` and `j0_k6_cyclotomic_chain`:
   `r ∣ Φ₆(p) → r ∣ (p^3 + 1) ∧ r ∣ (p^6 - 1)` for `Φ₆(p) = p^2 - p + 1`.
2. `j0_k6_exact_embedding_degree`: for any prime `r > 3` with `r ∣ Φ₆(p)`,
   `r ∣ (p^6 - 1)` and `r` divides none of `p - 1`, `p^2 - 1`, `p^3 - 1`.
3. `j0_order_cornacchia_norm`: from `4*p = t^2 + 3*v^2`, proves
   `4*(p + 1 - t) = (t - 2)^2 + 3*v^2`.
4. `j0_twist_cornacchia_norm`, `j0_curve_twist_order_sum`, and
   `j0_k6_twist_norms_and_sum`: proves `4*(p + 1 + t) = (t + 2)^2 + 3*v^2`
   and `(p + 1 - t) + (p + 1 + t) = 2*(p + 1)`.
5. `j0_sextic_twist_rotation`: `ℤ[ω]` unit rotation showing all six sextic
   twists of a `j = 0` curve satisfy Cornacchia norms with total order `6*(p + 1)`.
6. `j0_k6_trace_criterion`: whenever `r ∣ (p + 1 - t)`,
   `r ∣ Φ₆(p) ↔ r ∣ (t^2 - 3*t + 3)` (plus quadratic-twist analogue).
7. `j0_k6_trace_disc`, `j0_k6_trace_disc_pos`, `j0_k6_trace_disc_dvd`, and
   `j0_k6_cornacchia_factorization`: proves `4*(t^2 - 3*t + 3) = (2*t - 3)^2 + 3`,
   strict positivity, and the exact Cornacchia relation between `p + 1 - t` and
   `t^2 - 3*t + 3`.
-/

namespace J0BW6K6

/-- Sixth cyclotomic polynomial `Φ₆(p) = p^2 - p + 1`. -/
def phi6 (p : ℤ) : ℤ := p ^ 2 - p + 1

/-- Exact polynomial factorizations of `p^3 + 1` and `p^6 - 1` through `Φ₆(p)`. -/
theorem j0_k6_cyclotomic_poly_identities (p : ℤ) :
    p ^ 3 + 1 = (p + 1) * phi6 p ∧
    p ^ 6 - 1 = (p ^ 3 - 1) * (p + 1) * phi6 p := by
  dsimp only [phi6]
  constructor <;> ring

/-- **k = 6 cyclotomic divisibility chain**: if `r ∣ Φ₆(p) = p^2 - p + 1`,
then `r ∣ (p^3 + 1)` and `r ∣ (p^6 - 1)`. -/
theorem j0_k6_cyclotomic_chain {r p : ℤ} (h : r ∣ phi6 p) :
    r ∣ (p ^ 3 + 1) ∧ r ∣ (p ^ 6 - 1) := by
  rcases h with ⟨q, hq⟩
  constructor
  · refine ⟨(p + 1) * q, ?_⟩
    have h1 : p ^ 3 + 1 = (p + 1) * phi6 p := (j0_k6_cyclotomic_poly_identities p).1
    rw [h1, hq]
    ring
  · refine ⟨(p ^ 3 - 1) * (p + 1) * q, ?_⟩
    have h2 : p ^ 6 - 1 = (p ^ 3 - 1) * (p + 1) * phi6 p :=
      (j0_k6_cyclotomic_poly_identities p).2
    rw [h2, hq]
    ring

/-- **Exact embedding degree `k = 6` non-degeneracy**: if `r > 3` is a prime
integer (i.e. `Prime r` with `3 < r`) and `r ∣ Φ₆(p)`, then `r ∣ (p^6 - 1)`
and `r` divides none of `p - 1`, `p^2 - 1`, or `p^3 - 1`. -/
theorem j0_k6_exact_embedding_degree {r p : ℤ}
    (hr_prime : Prime r) (hr3 : 3 < r) (hphi : r ∣ phi6 p) :
    r ∣ (p ^ 6 - 1) ∧ ¬ (r ∣ (p - 1)) ∧ ¬ (r ∣ (p ^ 2 - 1)) ∧ ¬ (r ∣ (p ^ 3 - 1)) := by
  have hchain := j0_k6_cyclotomic_chain hphi
  have hnot1 : ¬ (r ∣ (1 : ℤ)) := by
    intro h1
    have hle := Int.le_of_dvd (by norm_num) h1
    omega
  have hnot2 : ¬ (r ∣ (2 : ℤ)) := by
    intro h2
    have hle := Int.le_of_dvd (by norm_num) h2
    omega
  have hnot3 : ¬ (r ∣ (3 : ℤ)) := by
    intro h3
    have hle := Int.le_of_dvd (by norm_num) h3
    omega
  have hpm1 : ¬ (r ∣ (p - 1)) := by
    intro hdiv
    have h1 : (1 : ℤ) = phi6 p - p * (p - 1) := by dsimp only [phi6]; ring
    rw [h1] at hnot1
    exact hnot1 (dvd_sub hphi (dvd_mul_of_dvd_right hdiv p))
  have hpp1 : ¬ (r ∣ (p + 1)) := by
    intro hdiv
    have h3 : (3 : ℤ) = phi6 p - (p - 2) * (p + 1) := by dsimp only [phi6]; ring
    rw [h3] at hnot3
    exact hnot3 (dvd_sub hphi (dvd_mul_of_dvd_right hdiv (p - 2)))
  have hp2 : ¬ (r ∣ (p ^ 2 - 1)) := by
    intro hdiv
    have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by ring
    rw [hfac] at hdiv
    rcases hr_prime.dvd_or_dvd hdiv with h1 | h2
    · exact hpm1 h1
    · exact hpp1 h2
  have hp3 : ¬ (r ∣ (p ^ 3 - 1)) := by
    intro hdiv
    have h2 : (2 : ℤ) = (p ^ 3 + 1) - (p ^ 3 - 1) := by ring
    rw [h2] at hnot2
    exact hnot2 (dvd_sub hchain.1 hdiv)
  exact ⟨hchain.2, hpm1, hp2, hp3⟩

/-- **Cornacchia curve-order norm on `j = 0`**:
from `4 * p = t^2 + 3 * v^2`, proves `4 * (p + 1 - t) = (t - 2)^2 + 3 * v^2`. -/
theorem j0_order_cornacchia_norm {p t v : ℤ} (hc : 4 * p = t ^ 2 + 3 * v ^ 2) :
    4 * (p + 1 - t) = (t - 2) ^ 2 + 3 * v ^ 2 := by
  linear_combination hc

/-- **Cornacchia quadratic-twist order norm on `j = 0`**:
from `4 * p = t^2 + 3 * v^2`, proves `4 * (p + 1 + t) = (t + 2)^2 + 3 * v^2`. -/
theorem j0_twist_cornacchia_norm {p t v : ℤ} (hc : 4 * p = t ^ 2 + 3 * v ^ 2) :
    4 * (p + 1 + t) = (t + 2) ^ 2 + 3 * v ^ 2 := by
  linear_combination hc

/-- **Curve + quadratic-twist order sum**:
`(p + 1 - t) + (p + 1 + t) = 2 * (p + 1)`. -/
theorem j0_curve_twist_order_sum (p t : ℤ) :
    (p + 1 - t) + (p + 1 + t) = 2 * (p + 1) := by
  ring

/-- Packaged `k = 6` quadratic-twist order norm and order sum theorem. -/
theorem j0_k6_twist_norms_and_sum {p t v : ℤ} (hc : 4 * p = t ^ 2 + 3 * v ^ 2) :
    4 * (p + 1 + t) = (t + 2) ^ 2 + 3 * v ^ 2 ∧
    (p + 1 - t) + (p + 1 + t) = 2 * (p + 1) :=
  ⟨j0_twist_cornacchia_norm hc, j0_curve_twist_order_sum p t⟩

/-- **Sextic-twist `ℤ[ω]` rotation**: since `4 * p = t^2 + 3 * v^2` implies
`t ≡ v (mod 2)`, writing `t = 2 * a + v` produces the rotated Cornacchia pairs
`(t₁, v₁) = (a + 2*v, a)` and `(t₂, v₂) = (a - v, a + v)` with the same norm
`4 * p`, so all six sextic twists have exact `4 * n_i = (t_i - 2)^2 + 3 * v_i^2`
norms and total order `6 * (p + 1)`. -/
theorem j0_sextic_twist_rotation {p a v : ℤ}
    (hc : 4 * p = (2 * a + v) ^ 2 + 3 * v ^ 2) :
    4 * p = (a + 2 * v) ^ 2 + 3 * a ^ 2 ∧
    4 * p = (a - v) ^ 2 + 3 * (a + v) ^ 2 ∧
    (p + 1 - (2 * a + v)) + (p + 1 + (2 * a + v)) +
    (p + 1 - (a + 2 * v)) + (p + 1 + (a + 2 * v)) +
    (p + 1 - (a - v)) + (p + 1 + (a - v)) = 6 * (p + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hc
  · linear_combination hc
  · ring

/-- Exact polynomial difference connecting `Φ₆(p)` and `t^2 - 3*t + 3` modulo `p + 1 - t`. -/
theorem j0_k6_trace_criterion_poly (p t : ℤ) :
    phi6 p - (t ^ 2 - 3 * t + 3) = (p + 1 - t) * (p + t - 2) := by
  dsimp only [phi6]
  ring

/-- **Exact `k = 6` trace criterion**: whenever `r ∣ (p + 1 - t)`,
`r ∣ Φ₆(p) ↔ r ∣ (t^2 - 3*t + 3)`. -/
theorem j0_k6_trace_criterion {r p t : ℤ} (hord : r ∣ (p + 1 - t)) :
    r ∣ phi6 p ↔ r ∣ (t ^ 2 - 3 * t + 3) := by
  have hdiff : r ∣ (phi6 p - (t ^ 2 - 3 * t + 3)) := by
    rw [j0_k6_trace_criterion_poly]
    exact dvd_mul_of_dvd_left hord (p + t - 2)
  constructor
  · intro hphi
    have heq : t ^ 2 - 3 * t + 3 = phi6 p - (phi6 p - (t ^ 2 - 3 * t + 3)) := by ring
    rw [heq]
    exact dvd_sub hphi hdiff
  · intro ht
    have heq : phi6 p = (t ^ 2 - 3 * t + 3) + (phi6 p - (t ^ 2 - 3 * t + 3)) := by ring
    rw [heq]
    exact dvd_add ht hdiff

/-- **Trace discriminant identity (`j0_k6_trace_disc`)**:
`4 * (t^2 - 3*t + 3) = (2*t - 3)^2 + 3`, showing `-3` is a quadratic residue
modulo every odd divisor of `t^2 - 3*t + 3`. -/
theorem j0_k6_trace_disc (t : ℤ) :
    4 * (t ^ 2 - 3 * t + 3) = (2 * t - 3) ^ 2 + 3 := by
  ring

/-- Strict positivity of the `k = 6` trace polynomial `t^2 - 3*t + 3` for all `t : ℤ`. -/
theorem j0_k6_trace_disc_pos (t : ℤ) : 0 < t ^ 2 - 3 * t + 3 := by
  have h : 4 * (t ^ 2 - 3 * t + 3) = (2 * t - 3) ^ 2 + 3 := j0_k6_trace_disc t
  have hsq : 0 ≤ (2 * t - 3) ^ 2 := sq_nonneg (2 * t - 3)
  linarith

/-- Divisibility corollary of `j0_k6_trace_disc`: if `r ∣ (t^2 - 3*t + 3)`,
then `r ∣ ((2*t - 3)^2 + 3)`. -/
theorem j0_k6_trace_disc_dvd {r t : ℤ} (h : r ∣ (t ^ 2 - 3 * t + 3)) :
    r ∣ ((2 * t - 3) ^ 2 + 3) := by
  rw [← j0_k6_trace_disc t]
  exact dvd_mul_of_dvd_right h 4

/-- **Cornacchia–trace factorization**: combining `4*p = t^2 + 3*v^2` with
`j0_k6_trace_disc` gives the exact algebraic factorization
`4*(p + 1 - t) - 4*v^2*(t^2 - 3*t + 3) = (t - 2 - v*(2*t - 3)) * (t - 2 + v*(2*t - 3))`. -/
theorem j0_k6_cornacchia_factorization {p t v : ℤ} (hc : 4 * p = t ^ 2 + 3 * v ^ 2) :
    4 * (p + 1 - t) - 4 * v ^ 2 * (t ^ 2 - 3 * t + 3) =
      (t - 2 - v * (2 * t - 3)) * (t - 2 + v * (2 * t - 3)) := by
  linear_combination hc

/-- **Quadratic-twist `k = 6` trace criterion & discriminant**:
whenever `r ∣ (p + 1 + t)`, `r ∣ Φ₆(p) ↔ r ∣ (t^2 + 3*t + 3)`, with
`4 * (t^2 + 3*t + 3) = (2*t + 3)^2 + 3`. -/
theorem j0_k6_twist_trace_criterion {r p t : ℤ} (hord : r ∣ (p + 1 + t)) :
    (r ∣ phi6 p ↔ r ∣ (t ^ 2 + 3 * t + 3)) ∧
    4 * (t ^ 2 + 3 * t + 3) = (2 * t + 3) ^ 2 + 3 := by
  have h1 : r ∣ (p + 1 - (-t)) := by
    convert hord using 1
    ring
  have h2 := j0_k6_trace_criterion h1
  constructor
  · convert h2 using 2
    ring
  · ring

end J0BW6K6
