import Mathlib

namespace ECDLP.CyclotomicTraceSubstitution

open Polynomial

/-- Evaluation of an integer polynomial preserves congruence modulo any integer. -/
theorem eval_modEq {P : ℤ[X]} {x y r : ℤ} (h : x ≡ y [ZMOD r]) :
    P.eval x ≡ P.eval y [ZMOD r] := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
      simp only [Polynomial.eval_monomial]
      exact (h.pow n).mul_left a

/-- For every cyclotomic index `k`, shifting the input by the modulus `r`
does not change the value modulo `r`. -/
theorem cyclotomic_shift_modEq (k : ℕ) (s r : ℤ) :
    (Polynomial.cyclotomic k ℤ).eval (s + r) ≡
      (Polynomial.cyclotomic k ℤ).eval s [ZMOD r] := by
  exact eval_modEq (P := Polynomial.cyclotomic k ℤ)
    (Int.add_modulus_modEq_iff.mpr (Int.ModEq.refl s))

/-- With `r = p + 1 - t`, cyclotomic divisibility at `p` is equivalent to
cyclotomic divisibility at `t - 1`. -/
theorem cyclotomic_dvd_iff_trace (k : ℕ) (p t r : ℤ) (hr : r = p + 1 - t) :
    r ∣ (Polynomial.cyclotomic k ℤ).eval p ↔
      r ∣ (Polynomial.cyclotomic k ℤ).eval (t - 1) := by
  have hp : p = (t - 1) + r := by omega
  have hmod : (Polynomial.cyclotomic k ℤ).eval p ≡
      (Polynomial.cyclotomic k ℤ).eval (t - 1) [ZMOD r] := by
    subst hp
    exact cyclotomic_shift_modEq k (t - 1) r
  constructor
  · intro hpdiv
    have hp0 : (Polynomial.cyclotomic k ℤ).eval p ≡ 0 [ZMOD r] :=
      Int.modEq_zero_iff_dvd.mpr hpdiv
    exact Int.modEq_zero_iff_dvd.mp (hmod.symm.trans hp0)
  · intro htdiv
    have ht0 : (Polynomial.cyclotomic k ℤ).eval (t - 1) ≡ 0 [ZMOD r] :=
      Int.modEq_zero_iff_dvd.mpr htdiv
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans ht0)

private lemma not_dvd_one_of_one_lt {p : ℤ} (hp : 1 < p) : ¬ p ∣ (1 : ℤ) := by
  intro h
  have hu : IsUnit p := isUnit_of_dvd_one h
  rcases Int.isUnit_iff.mp hu with h1 | hn1 <;> omega

private lemma not_dvd_neg_one_of_one_lt {p : ℤ} (hp : 1 < p) :
    ¬ p ∣ (-1 : ℤ) := by
  intro h
  exact not_dvd_one_of_one_lt hp (by simpa using h)

/-- For an anomalous curve with `r = p` (> 1), no positive cyclotomic index
can divide `Phi_k(p)`. -/
theorem anomalous_cyclotomic_exclusion
    (k : ℕ) (hk : 0 < k) (p : ℤ) (hp : 1 < p) :
    ¬ p ∣ (Polynomial.cyclotomic k ℤ).eval p := by
  have hzero : (Polynomial.cyclotomic k ℤ).eval p ≡
      (Polynomial.cyclotomic k ℤ).eval 0 [ZMOD p] := by
    simpa using cyclotomic_shift_modEq k 0 p
  have hdvdeq : p ∣ (Polynomial.cyclotomic k ℤ).eval p ↔
      p ∣ (Polynomial.cyclotomic k ℤ).eval 0 := by
    constructor
    · intro hpdiv
      have hp0 : (Polynomial.cyclotomic k ℤ).eval p ≡ 0 [ZMOD p] :=
        Int.modEq_zero_iff_dvd.mpr hpdiv
      exact Int.modEq_zero_iff_dvd.mp (hzero.symm.trans hp0)
    · intro h0div
      have h00 : (Polynomial.cyclotomic k ℤ).eval 0 ≡ 0 [ZMOD p] :=
        Int.modEq_zero_iff_dvd.mpr h0div
      exact Int.modEq_zero_iff_dvd.mp (hzero.trans h00)
  rw [hdvdeq]
  by_cases hk1 : k = 1
  · subst hk1
    rw [Polynomial.cyclotomic_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, zero_sub]
    exact not_dvd_neg_one_of_one_lt hp
  · have hk2 : 1 < k := by omega
    have hc : (Polynomial.cyclotomic k ℤ).coeff 0 = 1 :=
      Polynomial.cyclotomic_coeff_zero ℤ hk2
    rw [← Polynomial.coeff_zero_eq_eval_zero, hc]
    exact not_dvd_one_of_one_lt hp

/-- Explicit anomalous-cardinality exclusion: when `r = p + 1 - t` is the
curve order and the curve is anomalous (`r = p`), the trace is `t = 1` and
no positive cyclotomic index gives `r`-divisibility at `p`. -/
theorem anomalous_r_eq_p_exclusion
    (k : ℕ) (hk : 0 < k) (p t r : ℤ) (hp : 1 < p)
    (hr : r = p + 1 - t) (hanom : r = p) :
    t = 1 ∧ ¬ r ∣ (Polynomial.cyclotomic k ℤ).eval p := by
  have ht : t = 1 := by omega
  refine ⟨ht, ?_⟩
  rw [hanom]
  exact anomalous_cyclotomic_exclusion k hk p hp

/-- Corollary in terms of the direct anomalous identity `p = p + 1 - t`:
the trace equals `1` and no positive `Phi_k(p)` is divisible by `p`. -/
theorem anomalous_trace_one_and_exclusion
    (k : ℕ) (hk : 0 < k) (p t : ℤ) (hp : 1 < p)
    (hanom : p = p + 1 - t) :
    t = 1 ∧ ¬ p ∣ (Polynomial.cyclotomic k ℤ).eval p := by
  exact ⟨by omega, anomalous_cyclotomic_exclusion k hk p hp⟩

end ECDLP.CyclotomicTraceSubstitution
