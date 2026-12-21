import Mathlib.Tactic

/-!
# GLS Twist Endomorphism `ψ`, Quadratic-Extension Trace Factorization, and `ℤ[i]` Norm (D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic identities behind
the Galbraith-Lin-Scott (GLS) endomorphism `ψ` on quadratic twists `E'(F_{p^2})`:

1. `card_fp2_factors`: for any `CommRing R` and parameters `p, t`,
   `#E(F_{p^2}) = (p^2 + 1) - (t^2 - 2*p) = (p + 1 - t) * (p + 1 + t)`.
2. `gls_twist_card_sum_of_squares`: `#E'(F_{p^2}) = (p^2 + 1) + (t^2 - 2*p) = (p - 1)^2 + t^2`,
   exposing the exact Gaussian-integer norm structure.
3. `gls_endomorphism_order4`: for any additive endomorphism `ψ : G →+ G` with
   `∀ P, ψ (ψ P) = -P`, `ψ (ψ (ψ (ψ P))) = P` and `ψ (a • P) = a • ψ P`.
4. `gls_zi_norm_identity`: for `ψ : G →+ G` with `ψ (ψ P) = -P` and any `a b : ℤ`,
   applying `(a - b ψ) ∘ (a + b ψ)` yields `(a^2 + b^2) • P`.
5. `gls_scalar_decomp_exact`: if `ψ P = λ • P` and `k ≡ k1 + k2 * λ [ZMOD addOrderOf P]`,
   then `k • P = k1 • P + k2 • ψ P`.
6. `gls_norm_component_bound`: if `(a^2 + b^2 : ℝ) ≤ r` (`r ≥ 0`), then
   `|a| ≤ Real.sqrt r` and `|b| ≤ Real.sqrt r` (half-bitlength scalar bound).
-/

namespace GLSEndomorphism

/-- **1. Factorization of `#E(F_{p^2})` into `#E(F_p) * #E'(F_p)`**. -/
theorem card_fp2_factors {R : Type*} [CommRing R] (p t : R) :
    (p ^ 2 + 1) - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring

/-- **2. Quadratic twist order `#E'(F_{p^2})` is an exact sum of two squares**. -/
theorem gls_twist_card_sum_of_squares {R : Type*} [CommRing R] (p t : R) :
    (p ^ 2 + 1) + (t ^ 2 - 2 * p) = (p - 1) ^ 2 + t ^ 2 := by
  ring

/-- **3. Any endomorphism with `ψ^2 = -1` has order dividing 4 and commutes with `ℤ`-scaling**. -/
theorem gls_endomorphism_order4 {G : Type*} [AddCommGroup G]
    (ψ : G →+ G) (hsq : ∀ P : G, ψ (ψ P) = -P) (a : ℤ) (P : G) :
    ψ (ψ (ψ (ψ P))) = P ∧ ψ (a • P) = a • ψ P := by
  constructor
  · have h1 := hsq (ψ (ψ P))
    rw [h1, hsq P, neg_neg]
  · exact map_zsmul ψ a P

/-- **4. Exact Gaussian-integer norm identity** `(a - b ψ)(a + b ψ) = a^2 + b^2`. -/
theorem gls_zi_norm_identity {G : Type*} [AddCommGroup G]
    (ψ : G →+ G) (hsq : ∀ P : G, ψ (ψ P) = -P) (a b : ℤ) (P : G) :
    let Q := a • P + b • ψ P
    a • Q - b • ψ Q = (a ^ 2 + b ^ 2) • P := by
  dsimp only
  rw [map_add, map_zsmul, map_zsmul, hsq, smul_add, smul_add, smul_neg, smul_neg]
  rw [smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : (a * b) • ψ P - (b * a) • ψ P = 0 := by rw [mul_comm, sub_self]
  calc (a * a) • P + (a * b) • ψ P - ((b * a) • ψ P + -((b * b) • P))
      = (a * a) • P + (b * b) • P + ((a * b) • ψ P - (b * a) • ψ P) := by abel
    _ = (a ^ 2 + b ^ 2) • P := by
          rw [h1, add_zero, ← add_smul, sq, sq]

/-- **5. Exact GLS scalar decomposition** modulo `addOrderOf P`. -/
theorem gls_scalar_decomp_exact {G : Type*} [AddCommGroup G]
    (ψ : G →+ G) {P : G} {lam k k1 k2 : ℤ}
    (hlam : ψ P = lam • P)
    (hmod : (addOrderOf P : ℤ) ∣ (k - (k1 + k2 * lam))) :
    k • P = k1 • P + k2 • ψ P := by
  rcases hmod with ⟨q, hq⟩
  have hord : (addOrderOf P : ℤ) • P = 0 := by
    rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
  have hk : k = k1 + k2 * lam + q * (addOrderOf P : ℤ) := by linarith
  rw [hk, add_smul, mul_smul, hord, smul_zero, add_zero, add_smul, mul_smul, ← hlam]

/-- **6. Norm bound implies both scalar components satisfy `|a|, |b| ≤ √r`**. -/
theorem gls_norm_component_bound {a b r : ℝ} (h : a ^ 2 + b ^ 2 ≤ r) :
    |a| ≤ Real.sqrt r ∧ |b| ≤ Real.sqrt r := by
  have ha2 : a ^ 2 ≤ r := by nlinarith [sq_nonneg b]
  have hb2 : b ^ 2 ≤ r := by nlinarith [sq_nonneg a]
  constructor
  · exact (Real.le_sqrt (abs_nonneg a) (by linarith [sq_nonneg a])).mpr (by simpa [sq_abs] using ha2)
  · exact (Real.le_sqrt (abs_nonneg b) (by linarith [sq_nonneg b])).mpr (by simpa [sq_abs] using hb2)

end GLSEndomorphism
