import Mathlib.Tactic

/-!
# `ECDLP.R1008.H1`: CM norm identity, mod-6 divisibility, and lambda identity

For a prime-order `j = 0` CM curve `E_b / F_p : y^2 = x^3 + b` over a
pseudo-Mersenne prime `p = 2^k - c ≡ 1 (mod 3)`, the Frobenius trace `t`
satisfies `4 p = t^2 + 3 c^2` and the curve order is `r = p + 1 - t`.
The order-3 endomorphism `phi(x, y) = (beta x, y)` acts as scalar
`lambda` on `<P>` of order `r`, so `lambda^2 + lambda + 1 ≡ 0 (mod r)`.

This file proves, with no `sorry` and no custom axioms:

* `cm_norm_identity`: `4 p = t^2 + 3 c^2` and `r = p + 1 - t` imply
  `4 r = (t - 2)^2 + 3 c^2`;
* `three_dvd_pred`: `4 r = (t - 2)^2 + 3 c^2` and `3 ∤ r` imply
  `3 ∣ (r - 1)` (because `4 r ≡ (t - 2)^2 (mod 3)` and a nonzero square
  modulo 3 equals 1);
* `six_dvd_pred`: together with `2 ∤ r` (i.e. `r` odd), this gives
  `6 ∣ (r - 1)`;
* `lambda_identity`: the exact polynomial identity
  `(2 lambda + 1)^2 + 3 = 4 (lambda^2 + lambda + 1)`;
* `neg_three_dvd`: if `r ∣ lambda^2 + lambda + 1`, then
  `r ∣ (2 lambda + 1)^2 + 3`, i.e. `-3` is a quadratic residue modulo `r`
  with witness `2 lambda + 1`;
* `H1`: the combined statement `ECDLP.R1008.H1`.

Note: the bare conjunction "`r` odd and `3 ∤ r`" alone does NOT imply
`6 ∣ (r - 1)` (e.g. `r = 5`). The norm identity `4 r = (t - 2)^2 + 3 c^2`
is what forces `r ≡ 1 (mod 3)`.
-/

namespace ECDLP.R1008

/-- From `4 p = t^2 + 3 c^2` and `r = p + 1 - t`, derive the shifted CM
norm identity `4 r = (t - 2)^2 + 3 c^2`. -/
theorem cm_norm_identity (p r t c : ℤ)
    (hp : 4 * p = t ^ 2 + 3 * c ^ 2) (hr : r = p + 1 - t) :
    4 * r = (t - 2) ^ 2 + 3 * c ^ 2 := by
  rw [hr]
  linear_combination hp

/-- Every element of `ZMod 3` has square `0` or `1`. -/
theorem zmod3_sq (a : ZMod 3) : a ^ 2 = 0 ∨ a ^ 2 = 1 := by
  fin_cases a <;> decide

/-- Casting the shifted norm identity into `ZMod 3` eliminates the `3 c^2`
term and reduces `4 r` to `r`. -/
theorem zmod3_norm_reduction (r t c : ℤ)
    (h : 4 * r = (t - 2) ^ 2 + 3 * c ^ 2) :
    (r : ZMod 3) = ((t - 2 : ℤ) : ZMod 3) ^ 2 := by
  have hcast : ((4 * r : ℤ) : ZMod 3) =
      (((t - 2) ^ 2 + 3 * c ^ 2 : ℤ) : ZMod 3) := by
    rw [h]
  push_cast at hcast
  have h4 : (4 : ZMod 3) = 1 := by decide
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h4, one_mul, h3, zero_mul, add_zero] at hcast
  simpa using hcast

/-- The shifted CM norm identity and `3 ∤ r` force `3 ∣ (r - 1)`. -/
theorem three_dvd_pred (r t c : ℤ)
    (h : 4 * r = (t - 2) ^ 2 + 3 * c ^ 2) (h3 : ¬ (3 : ℤ) ∣ r) :
    (3 : ℤ) ∣ r - 1 := by
  have hr : (r : ZMod 3) = ((t - 2 : ℤ) : ZMod 3) ^ 2 :=
    zmod3_norm_reduction r t c h
  have hsq := zmod3_sq ((t - 2 : ℤ) : ZMod 3)
  have hrne : (r : ZMod 3) ≠ 0 := by
    intro hz
    exact h3 ((ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hz)
  have hr1 : (r : ZMod 3) = 1 := by
    rcases hsq with h0 | h1
    · rw [hr, h0] at hrne
      exact absurd rfl hrne
    · rw [hr, h1]
  have h0 : ((r - 1 : ℤ) : ZMod 3) = 0 := by
    push_cast
    rw [hr1]
    norm_num
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (r - 1) 3).mp h0

/-- Oddness (`2 ∤ r`) and `3 ∣ (r - 1)` combine to `6 ∣ (r - 1)`. -/
theorem six_dvd_of_two_three (r : ℤ)
    (h2 : ¬ (2 : ℤ) ∣ r) (h3 : (3 : ℤ) ∣ r - 1) : (6 : ℤ) ∣ r - 1 := by
  have h2d : (2 : ℤ) ∣ r - 1 := by omega
  omega

/-- Full mod-6 conclusion from the CM norm data. -/
theorem six_dvd_pred (r t c : ℤ)
    (h : 4 * r = (t - 2) ^ 2 + 3 * c ^ 2)
    (hodd : ¬ (2 : ℤ) ∣ r) (h3 : ¬ (3 : ℤ) ∣ r) :
    (6 : ℤ) ∣ r - 1 := by
  have h3d : (3 : ℤ) ∣ r - 1 := three_dvd_pred r t c h h3
  exact six_dvd_of_two_three r hodd h3d

/-- Full mod-6 conclusion stated directly in terms of `p, t, c` via
`4 p = t^2 + 3 c^2` and `r = p + 1 - t`. -/
theorem six_dvd_of_cm_data (p r t c : ℤ)
    (hp : 4 * p = t ^ 2 + 3 * c ^ 2) (hr : r = p + 1 - t)
    (hodd : ¬ (2 : ℤ) ∣ r) (h3 : ¬ (3 : ℤ) ∣ r) :
    (6 : ℤ) ∣ r - 1 := by
  have hnorm : 4 * r = (t - 2) ^ 2 + 3 * c ^ 2 :=
    cm_norm_identity p r t c hp hr
  exact six_dvd_pred r t c hnorm hodd h3

/-- The exact lambda identity `(2 lambda + 1)^2 + 3 = 4(lambda^2+lambda+1)`. -/
theorem lambda_identity (lambda : ℤ) :
    (2 * lambda + 1) ^ 2 + 3 = 4 * (lambda ^ 2 + lambda + 1) := by
  ring

/-- If `lambda^2 + lambda + 1 ≡ 0 (mod r)`, then
`(2 lambda + 1)^2 + 3 ≡ 0 (mod r)`, so `-3` is a square modulo `r`. -/
theorem neg_three_dvd (r lambda : ℤ)
    (h : r ∣ lambda ^ 2 + lambda + 1) :
    r ∣ (2 * lambda + 1) ^ 2 + 3 := by
  rw [lambda_identity lambda]
  exact dvd_mul_of_dvd_right h 4

/-- `ECDLP.R1008.H1`: combined norm identity, mod-6 divisibility, the
lambda polynomial identity, and the `-3` quadratic-residue forcing. -/
theorem H1 :
    (∀ p r t c : ℤ, 4 * p = t ^ 2 + 3 * c ^ 2 → r = p + 1 - t →
      4 * r = (t - 2) ^ 2 + 3 * c ^ 2) ∧
    (∀ p r t c : ℤ, 4 * p = t ^ 2 + 3 * c ^ 2 → r = p + 1 - t →
      ¬ (2 : ℤ) ∣ r → ¬ (3 : ℤ) ∣ r → (6 : ℤ) ∣ r - 1) ∧
    (∀ lambda : ℤ, (2 * lambda + 1) ^ 2 + 3 = 4 * (lambda ^ 2 + lambda + 1)) ∧
    (∀ r lambda : ℤ, r ∣ lambda ^ 2 + lambda + 1 →
      r ∣ (2 * lambda + 1) ^ 2 + 3) :=
  ⟨cm_norm_identity, six_dvd_of_cm_data, lambda_identity, neg_three_dvd⟩

end ECDLP.R1008
