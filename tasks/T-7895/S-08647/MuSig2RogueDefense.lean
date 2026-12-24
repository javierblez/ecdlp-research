import Mathlib

/-!
# MuSig2 5-Party Aggregation, Rogue-Key Defense & 2D GLV Verification (`T-7895` / `R906`)

Machine-checks the algebraic identities underlying `verify_t7895.py`:
1. `rogue_key_naive_cancellation`: without KeyAgg weights `a_i`, setting
   `P_rogue = d_star • G - ∑_{i ∈ H} P_i` makes `(∑_{i ∈ H} P_i) + P_rogue = d_star • G`,
   allowing unilateral rogue-key forgery under `d_star`.
2. `rogue_key_musig2_residual`: with KeyAgg weights `a_i` and rogue weight `a_r`,
   `(∑_{i ∈ H} a_i • P_i) + a_r • P_rogue = (a_r * d_star) • G + ∑_{i ∈ H} (a_i - a_r) • P_i`,
   preserving a non-canceling honest-key linear combination whenever `a_i ≠ a_r`.
3. `musig2_parity_sign_soundness`: exact completeness of 2-round MuSig2 partial signatures
   with BIP-340 even-`y` parity sign flips `g_acc, r_sign ∈ {1, -1}`.
4. `glv_bip340_verify_equiv`: exact equivalence between standard BIP-340 verification
   `s • G + (-e) • P` and 2D GLV-decomposed 4-term verification
   `s₁ • G + s₂ • φ(G) + e₁ • P + e₂ • φ(P)` when `φ(X) = λ • X`.
-/

namespace ECDLP.R906J0.MuSig2

open Finset BigOperators

section GroupIdentities

variable {G : Type*} [AddCommGroup G]

/-- Without KeyAgg coefficients (`a_i = 1`), choosing `P_rogue = d_star • Gen - ∑_{i ∈ H} P_i`
cancels all honest public keys identically, leaving `P_agg = d_star • Gen`. -/
theorem rogue_key_naive_cancellation {ι : Type*} (H : Finset ι)
    (Gen : G) (d_star : ℤ) (P : ι → G) :
    let P_rogue := d_star • Gen - ∑ i ∈ H, P i
    (∑ i ∈ H, P i) + P_rogue = d_star • Gen := by
  dsimp only
  abel

/-- With MuSig2 KeyAgg coefficients `a_i` and rogue weight `a_r`, the same rogue-key
construction `P_rogue = d_star • Gen - ∑_{i ∈ H} P_i` fails to cancel the honest keys,
leaving the explicit residual `∑_{i ∈ H} (a_i - a_r) • P_i`. -/
theorem rogue_key_musig2_residual {ι : Type*} (H : Finset ι)
    (Gen : G) (d_star a_r : ℤ) (a : ι → ℤ) (P : ι → G) :
    let P_rogue := d_star • Gen - ∑ i ∈ H, P i
    (∑ i ∈ H, a i • P i) + a_r • P_rogue =
      (a_r * d_star) • Gen + ∑ i ∈ H, (a i - a_r) • P i := by
  dsimp only
  rw [smul_sub, mul_zsmul, Finset.smul_sum]
  have hsub : (∑ i ∈ H, a i • P i) - ∑ i ∈ H, a_r • P i = ∑ i ∈ H, (a i - a_r) • P i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [sub_zsmul]
    abel
  rw [← hsub]
  abel

/-- For a single honest key `P_h` with `addOrderOf P_h = r`, if `a_h ≢ a_r (mod r)`, then
the residual `(a_h - a_r) • P_h` is strictly nonzero, blocking naive rogue-key cancellation. -/
theorem rogue_key_residual_nonzero (P_h : G) (r : ℕ) (a_h a_r : ℤ)
    (hord : addOrderOf P_h = r) (hne : ¬ ((r : ℤ) ∣ (a_h - a_r))) :
    (a_h - a_r) • P_h ≠ 0 := by
  intro hzero
  have hdvd : (addOrderOf P_h : ℤ) ∣ (a_h - a_r) :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr hzero
  rw [hord] at hdvd
  exact hne hdvd

/-- Exact completeness of 2-round MuSig2 with BIP-340 even-`y` parity flips `r_sign, g_acc`:
if `s_i = r_sign * (k1_i + b * k2_i) + e * g_acc * a_i * d_i`, then
`(∑ s_i) • Gen = r_sign • (∑ k1_i • Gen + b • ∑ k2_i • Gen) + e • (g_acc • ∑ (a_i * d_i) • Gen)`. -/
theorem musig2_parity_sign_soundness {ι : Type*} (S : Finset ι)
    (Gen : G) (r_sign g_acc b e : ℤ) (k1 k2 a d : ι → ℤ) :
    (∑ i ∈ S, (r_sign * (k1 i + b * k2 i) + e * g_acc * a i * d i)) • Gen =
      r_sign • ((∑ i ∈ S, k1 i • Gen) + b • (∑ i ∈ S, k2 i • Gen)) +
      e • (g_acc • (∑ i ∈ S, (a i * d i) • Gen)) := by
  rw [Finset.sum_smul]
  have hterm : ∀ i ∈ S,
      (r_sign * (k1 i + b * k2 i) + e * g_acc * a i * d i) • Gen =
        (r_sign • (k1 i • Gen) + r_sign • (b • (k2 i • Gen))) +
          e • (g_acc • ((a i * d i) • Gen)) := by
    intro i _
    have hlhs : (r_sign * (k1 i + b * k2 i) + e * g_acc * a i * d i) =
        (r_sign * k1 i + r_sign * (b * k2 i)) + e * (g_acc * (a i * d i)) := by ring
    rw [hlhs, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, mul_zsmul, mul_zsmul, mul_zsmul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum,
      ← Finset.smul_sum, ← Finset.smul_sum, ← smul_add]

/-- Exact equivalence of 2D GLV-accelerated BIP-340 verification:
when `φ` acts as multiplication by `λ` on `Gen` and `P` (`φ Gen = λ • Gen`, `φ P = λ • P`),
`s ≡ s₁ + s₂ * λ (mod r)`, and `-e ≡ e₁ + e₂ * λ (mod r)` with `addOrderOf Gen = r` and
`r • P = 0`, then `s • Gen - e • P = (s₁ • Gen + s₂ • φ Gen) + (e₁ • P + e₂ • φ P)`. -/
theorem glv_bip340_verify_equiv (Gen P : G) (φ : G → G) (r : ℕ)
    (lam s e s₁ s₂ e₁ e₂ : ℤ)
    (hordG : (r : ℤ) • Gen = 0) (hordP : (r : ℤ) • P = 0)
    (hφG : φ Gen = lam • Gen) (hφP : φ P = lam • P)
    (hs : (r : ℤ) ∣ (s - (s₁ + s₂ * lam)))
    (he : (r : ℤ) ∣ ((-e) - (e₁ + e₂ * lam))) :
    s • Gen - e • P = (s₁ • Gen + s₂ • φ Gen) + (e₁ • P + e₂ • φ P) := by
  rcases hs with ⟨qs, hqs⟩
  rcases he with ⟨qe, hqe⟩
  have hs_eq : s • Gen = (s₁ + s₂ * lam) • Gen := by
    have h1 : s = (s₁ + s₂ * lam) + qs * (r : ℤ) := by linarith
    rw [h1, add_zsmul, mul_zsmul, hordG, smul_zero, add_zero]
  have he_eq : (-e) • P = (e₁ + e₂ * lam) • P := by
    have h2 : -e = (e₁ + e₂ * lam) + qe * (r : ℤ) := by linarith
    rw [h2, add_zsmul, mul_zsmul, hordP, smul_zero, add_zero]
  have hsub_eq : s • Gen - e • P = s • Gen + (-e) • P := by
    rw [neg_zsmul, sub_eq_add_neg]
  rw [hsub_eq, hs_eq, he_eq, hφG, hφP, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]

end GroupIdentities

end ECDLP.R906J0.MuSig2
