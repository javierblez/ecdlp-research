import Mathlib.Tactic

/-!
# Schoof's Algorithm Modular Frobenius Equations, Elkies/Atkin Dichotomy, and Hasse-CRT Sufficiency (D-05)

Original Lean 4 + Mathlib formalization of the exact algebraic and number-theoretic
equations driving Schoof and Schoof-Elkies-Atkin (SEA) elliptic curve point counting:

1. `schoof_charpoly_unique_mod_l`: if `π^2(P) + q•P = t1•π(P)` and
   `π^2(P) + q•P = t2•π(P)` in an `AddCommGroup`, then
   `(addOrderOf (π P) : ℤ) ∣ (t1 - t2)` (uniquely pinning `t mod ℓ`).
2. `schoof_hasse_crt_unique`: pure integer Hasse-CRT sufficiency: if
   `t1^2 ≤ 4*q`, `t2^2 ≤ 4*q`, `(M : ℤ) ∣ (t1 - t2)`, and `16 * q < M^2`
   (i.e. `M > 4√q`), then `t1 = t2`!
3. `schoof_elkies_splits`: over any `CommRing R`, if `δ^2 = t^2 - 4*q` and `2` is
   invertible (`Field F` with `char ≠ 2`), setting `λ = (t + δ)/2` and `μ = (t - δ)/2`
   factors `X^2 - t*X + q = (X - λ)*(X - μ)`.
4. `schoof_elkies_trace_recovery`: over any `Field F`, if `λ ≠ 0` satisfies
   `λ^2 - t*λ + q = 0`, then `t = λ + q * λ⁻¹` (exact Elkies trace formula).
5. `schoof_atkin_no_root`: over any `Field F` with `(2 : F) ≠ 0`, if `t^2 - 4*q` is
   NOT a square in `F`, then `X^2 - t*X + q` has NO root in `F` (exact Atkin criterion).
6. `schoof_disc_complete_square`: universal identity
   `(2*λ - t)^2 = t^2 - 4*q + 4*(λ^2 - t*λ + q)` over any `CommRing R`.
-/

namespace SchoofFrobeniusModL

/-- **1. Uniqueness of Frobenius trace `t` modulo `addOrderOf (π P)`**. -/
theorem schoof_charpoly_unique_mod_l {G : Type*} [AddCommGroup G]
    {piP pi2P : G} {q t1 t2 : ℤ}
    (h1 : pi2P + q • piP = t1 • piP)
    (h2 : pi2P + q • piP = t2 • piP) :
    (addOrderOf piP : ℤ) ∣ (t1 - t2) := by
  apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
  rw [sub_smul, ← h1, ← h2, sub_self]

/-- **2. Pure-integer Hasse-CRT sufficiency**: `M > 4√q` (`16*q < M^2`) pins `t` uniquely. -/
theorem schoof_hasse_crt_unique {q M t1 t2 : ℤ}
    (hM : 0 < M) (hbig : 16 * q < M ^ 2)
    (ht1 : t1 ^ 2 ≤ 4 * q) (ht2 : t2 ^ 2 ≤ 4 * q)
    (hdvd : M ∣ (t1 - t2)) :
    t1 = t2 := by
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; simp at hk; exact hne (sub_eq_zero.mp hk)
  have hk_sq : 1 ≤ k ^ 2 := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    nlinarith [sq_abs k]
  have hdiff_sq : (t1 - t2) ^ 2 ≤ 16 * q := by
    nlinarith [sq_nonneg (t1 + t2)]
  have hlow : M ^ 2 ≤ (t1 - t2) ^ 2 := by
    rw [hk]; nlinarith
  linarith

/-- **3. Universal completing-the-square identity** for the Frobenius characteristic polynomial. -/
theorem schoof_disc_complete_square {R : Type*} [CommRing R] (t q lam : R) :
    (2 * lam - t) ^ 2 = (t ^ 2 - 4 * q) + 4 * (lam ^ 2 - t * lam + q) := by
  ring

/-- **4. Elkies splitting**: when `δ^2 = t^2 - 4*q` (`2 ≠ 0`), the charpoly factors linearly. -/
theorem schoof_elkies_splits {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {t q δ : F} (hsq : δ ^ 2 = t ^ 2 - 4 * q) (X : F) :
    let lam := (t + δ) / 2
    let mu := (t - δ) / 2
    X ^ 2 - t * X + q = (X - lam) * (X - mu) := by
  dsimp only
  field_simp [h2]
  linear_combination hsq

/-- **5. Exact Elkies trace recovery formula**: `λ ≠ 0 ∧ λ^2 - t*λ + q = 0 → t = λ + q * λ⁻¹`. -/
theorem schoof_elkies_trace_recovery {F : Type*} [Field F]
    {t q lam : F} (hlam : lam ≠ 0) (hroot : lam ^ 2 - t * lam + q = 0) :
    t = lam + q * lam⁻¹ := by
  have ht : t * lam = lam ^ 2 + q := by linear_combination -hroot
  field_simp [hlam]
  linear_combination ht

/-- **6. Exact Atkin non-splitting criterion**: non-square discriminant forbids roots in `F`. -/
theorem schoof_atkin_no_root {F : Type*} [Field F]
    {t q : F} (hnsq : ¬ ∃ δ : F, δ ^ 2 = t ^ 2 - 4 * q) (lam : F) :
    lam ^ 2 - t * lam + q ≠ 0 := by
  intro hroot
  apply hnsq
  refine ⟨2 * lam - t, ?_⟩
  have h := schoof_disc_complete_square t q lam
  rw [hroot, mul_zero, add_zero] at h
  exact h

end SchoofFrobeniusModL
