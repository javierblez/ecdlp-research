import Mathlib.Tactic

namespace ECDLP.R356

/--
Main theorem `ECDLP.R356.H2`: Schoof-Elkies-Atkin (SEA) Elkies eigenvalue trace recovery
and Frobenius discriminant squareness modulo `ℓ`.
Whenever `ℓ ∣ (lam^2 - t * lam + p)` and `ℓ ∣ (lam * inv - 1)`, we have:
1. `ℓ ∣ (t - (lam + p * inv))` (exact recovery of Frobenius trace `t mod ℓ`);
2. `ℓ ∣ ((t^2 - 4 * p) - (2 * lam - t)^2)` (Frobenius discriminant is a square mod `ℓ`).
-/
theorem H2 (ℓ lam inv t p : Int)
    (hchar : ℓ ∣ lam ^ 2 - t * lam + p)
    (hinv : ℓ ∣ lam * inv - 1) :
    ℓ ∣ t - (lam + p * inv) ∧
    ℓ ∣ (t ^ 2 - 4 * p) - (2 * lam - t) ^ 2 := by
  rcases hchar with ⟨k1, hk1⟩
  rcases hinv with ⟨k2, hk2⟩
  constructor
  · refine ⟨-(t - lam) * k2 - inv * k1, ?_⟩
    linear_combination -(t - lam) * hk2 - inv * hk1
  · refine ⟨-4 * k1, ?_⟩
    linear_combination -4 * hk1

/--
Conjugate Elkies eigenvalue and Vieta relations modulo `ℓ`:
under the hypotheses of `H2`, setting `μ = p * inv` yields a second Frobenius eigenvalue
satisfying `ℓ ∣ (μ^2 - t * μ + p)`, `ℓ ∣ ((lam + μ) - t)`, and `ℓ ∣ (lam * μ - p)`.
-/
theorem elkies_conjugate_vieta (ℓ lam inv t p : Int)
    (hchar : ℓ ∣ lam ^ 2 - t * lam + p)
    (hinv : ℓ ∣ lam * inv - 1) :
    let μ := p * inv
    ℓ ∣ μ ^ 2 - t * μ + p ∧
    ℓ ∣ (lam + μ) - t ∧
    ℓ ∣ lam * μ - p := by
  intro μ
  have h2 := H2 ℓ lam inv t p hchar hinv
  rcases h2.1 with ⟨k0, hk0⟩
  rcases hinv with ⟨k2, hk2⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [μ]
    refine ⟨-(p * inv) * k0 - p * k2, ?_⟩
    linear_combination -(p * inv) * hk0 - p * hk2
  · dsimp only [μ]
    exact ⟨-k0, by linear_combination -hk0⟩
  · dsimp only [μ]
    refine ⟨p * k2, ?_⟩
    linear_combination p * hk2

/--
Exact Elkies vs. Atkin splitting criterion over any field `F` of characteristic `≠ 2`
(in particular `F = ZMod ℓ` for every odd prime `ℓ`):
the Frobenius characteristic polynomial `X^2 - t * X + p` has a root `lam : F`
(i.e., `ℓ` is an Elkies prime) if and only if the Frobenius discriminant `t^2 - 4 * p`
is a square in `F`.
-/
theorem elkies_iff_discriminant_isSquare {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (t p : F) :
    (∃ lam : F, lam ^ 2 - t * lam + p = 0) ↔ IsSquare (t ^ 2 - 4 * p) := by
  constructor
  · rintro ⟨lam, hlam⟩
    refine ⟨2 * lam - t, ?_⟩
    linear_combination -4 * hlam
  · rintro ⟨s, hs⟩
    refine ⟨(t + s) / 2, ?_⟩
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hmul : 4 * (((t + s) / 2) ^ 2 - t * ((t + s) / 2) + p) = 0 := by
      have h2eq : 2 * ((t + s) / 2) = t + s := mul_div_cancel₀ (t + s) h2
      have h4sq : 4 * ((t + s) / 2) ^ 2 = (t + s) ^ 2 := by
        calc
          4 * ((t + s) / 2) ^ 2 = (2 * ((t + s) / 2)) ^ 2 := by ring
          _ = (t + s) ^ 2 := by rw [h2eq]
      linear_combination h4sq - 2 * t * h2eq - hs
    exact (mul_eq_zero.mp hmul).resolve_left h4

/--
Field-level Elkies trace recovery and discriminant identity:
over any field `F`, if `lam ≠ 0` satisfies `lam^2 - t * lam + p = 0`, then
`t = lam + p * lam⁻¹` and `t^2 - 4 * p = (lam - p * lam⁻¹)^2`.
-/
theorem elkies_field_trace_recovery {F : Type*} [Field F] (lam t p : F)
    (hlam : lam ≠ 0) (hchar : lam ^ 2 - t * lam + p = 0) :
    t = lam + p * lam⁻¹ ∧ t ^ 2 - 4 * p = (lam - p * lam⁻¹) ^ 2 := by
  have ht : t = lam + p * lam⁻¹ := by
    have h1 : lam * (t - (lam + p * lam⁻¹)) = 0 := by
      have hmul : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
      linear_combination -hchar - p * hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hlam)
  constructor
  · exact ht
  · rw [ht]
    have hmul : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
    linear_combination 4 * p * hmul

end ECDLP.R356
