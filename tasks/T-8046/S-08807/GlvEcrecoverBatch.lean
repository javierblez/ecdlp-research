import Mathlib

/-!
# T-8046 (J0-ECDSA-Ecrecover.3): Lean 4 Formalization of 2D GLV Decomposition,
# 4D Simultaneous MSM `ecrecover`, and Randomized Batch ECDSA Verification

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. `secp256k1_glv_constants`: exact verification of secp256k1's GLV endomorphism
   constants (`β² + β + 1 ≡ 0 (mod p)`, `λ² + λ + 1 ≡ 0 (mod r)`) and the short
   Babai lattice basis `(a₁, b₁), (a₂, b₂)` (`a₁ b₂ - b₁ a₂ = r`,
   `a₁ + b₁ λ ≡ 0 (mod r)`, `a₂ + b₂ λ ≡ 0 (mod r)`).
2. `glv_babai_split_congruence`: for any `k, c₁, c₂ : ℤ`, setting
   `k₁ = k - c₁ * a₁ - c₂ * a₂` and `k₂ = -c₁ * b₁ - c₂ * b₂` satisfies
   `r ∣ (k₁ + k₂ * λ - k)` whenever `r ∣ (a₁ + b₁ * λ)` and `r ∣ (a₂ + b₂ * λ)`.
3. `glv_4d_ecrecover_eq`: over any prime-order `ZMod r`-module `E` with
   endomorphism `phi : E → E` (`phi P = λ • P`), if `u₁ = k₁ + k₂ * λ` and
   `u₂ = k₃ + k₄ * λ`, then the 4D GLV simultaneous multi-scalar product
   `k₁ • R + k₂ • phi R + k₃ • G + k₄ • phi G` equals `u₁ • R + u₂ • G`, and
   recovers exact `Q = d • G` under the ECDSA signing equation.
4. `batch_ecdsa_completeness`: if every signature `i < N` satisfies
   `s i • R i = z i • G + Rx i • Q i`, then for ANY weights `w : ℕ → ZMod r`,
   `∑ i ∈ Finset.range N, (w i * s i) • R i =
     (∑ i ∈ Finset.range N, w i * z i) • G + ∑ i ∈ Finset.range N, (w i * Rx i) • Q i`.
5. `batch_ecdsa_single_fault_soundness`: if exactly one signature `i₀ < N` is
   invalid (`s i₀ • R i₀ ≠ z i₀ • G + Rx i₀ • Q i₀`, all other `i ≠ i₀` valid)
   and `w i₀ ≠ 0`, then the randomized batch verification equation strictly fails.
-/

namespace GlvEcrecoverBatch

section GLVConstantsAndSplit

/-- **Exact secp256k1 GLV endomorphism and Babai lattice basis constants**:
proves `β² + β + 1 ≡ 0 (mod p)`, `λ² + λ + 1 ≡ 0 (mod r)`,
`a₁ b₂ - b₁ a₂ = r`, `r ∣ (a₁ + b₁ λ)`, and `r ∣ (a₂ + b₂ λ)`. -/
theorem secp256k1_glv_constants :
    let p : ℤ := 115792089237316195423570985008687907853269984665640564039457584007908834671663
    let r : ℤ := 115792089237316195423570985008687907852837564279074904382605163141518161494337
    let beta : ℤ := 55594575648329892869085402983802832744385952214688224221778511981742606582254
    let lam  : ℤ := 37718080363155996902926221483475020450927657555482586988616620542887997980018
    let a1   : ℤ := 64502973549206556628585045361533709077
    let b1   : ℤ := -303414439467246543595250775667605759171
    let a2   : ℤ := 367917413016453100223835821029139468248
    let b2   : ℤ := 64502973549206556628585045361533709077
    (beta ^ 2 + beta + 1) % p = 0 ∧
    (lam ^ 2 + lam + 1) % r = 0 ∧
    a1 * b2 - b1 * a2 = r ∧
    (a1 + b1 * lam) % r = 0 ∧
    (a2 + b2 * lam) % r = 0 := by
  norm_num

/-- **GLV Babai split congruence over `ℤ`**:
if `r ∣ (a₁ + b₁ * λ)` and `r ∣ (a₂ + b₂ * λ)`, then for every `k, c₁, c₂ : ℤ`,
`k₁ = k - c₁ * a₁ - c₂ * a₂` and `k₂ = -c₁ * b₁ - c₂ * b₂` satisfy
`r ∣ (k₁ + k₂ * λ - k)`. -/
theorem glv_babai_split_congruence (r lam a1 b1 a2 b2 k c1 c2 : ℤ)
    (hv1 : r ∣ a1 + b1 * lam)
    (hv2 : r ∣ a2 + b2 * lam) :
    let k1 := k - c1 * a1 - c2 * a2
    let k2 := -c1 * b1 - c2 * b2
    r ∣ k1 + k2 * lam - k := by
  intro k1 k2
  have h1 : r ∣ (-c1) * (a1 + b1 * lam) := dvd_mul_of_dvd_right hv1 (-c1)
  have h2 : r ∣ (-c2) * (a2 + b2 * lam) := dvd_mul_of_dvd_right hv2 (-c2)
  have hsum : r ∣ (-c1) * (a1 + b1 * lam) + (-c2) * (a2 + b2 * lam) := dvd_add h1 h2
  have hid : (-c1) * (a1 + b1 * lam) + (-c2) * (a2 + b2 * lam) = k1 + k2 * lam - k := by
    dsimp only [k1, k2]; ring
  rw [hid] at hsum
  exact hsum

end GLVConstantsAndSplit

section GLV4DEcrecover

variable {r : ℕ} [Fact r.Prime]
variable {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **4D GLV simultaneous MSM `ecrecover` exactness**:
with endomorphism `phi P = λ • P`, splitting `u₁ = k₁ + k₂ * λ` and `u₂ = k₃ + k₄ * λ`
satisfies `k₁ • R + k₂ • phi R + k₃ • G + k₄ • phi G = u₁ • R + u₂ • G`, and when
`u₁ = Rx⁻¹ * s`, `u₂ = -(Rx⁻¹ * z)`, `R = k • G`, `k * s = z + Rx * d`, recovers `d • G`. -/
theorem glv_4d_ecrecover_eq (G : E) (phi : E → E) (lam : ZMod r)
    (hphi : ∀ P : E, phi P = lam • P)
    (d k z Rx s k1 k2 k3 k4 : ZMod r)
    (hRx : Rx ≠ 0) (hsig : k * s = z + Rx * d)
    (hu1 : k1 + k2 * lam = Rx⁻¹ * s)
    (hu2 : k3 + k4 * lam = -(Rx⁻¹ * z)) :
    let R := k • G
    k1 • R + k2 • phi R + k3 • G + k4 • phi G = d • G := by
  intro R
  rw [hphi R, hphi G, smul_smul k2 lam R, smul_smul k4 lam G]
  have hL : k1 • R + (k2 * lam) • R + k3 • G + (k4 * lam) • G =
      (k1 + k2 * lam) • R + (k3 + k4 * lam) • G := by
    rw [add_smul, add_smul]
    abel
  rw [hL, hu1, hu2]
  dsimp only [R]
  rw [smul_smul, ← add_smul]
  have hcoeff : Rx⁻¹ * s * k + -(Rx⁻¹ * z) = d := by
    have hmul : Rx⁻¹ * Rx = 1 := inv_mul_cancel₀ hRx
    calc
      Rx⁻¹ * s * k + -(Rx⁻¹ * z) = Rx⁻¹ * (k * s - z) := by ring
      _ = Rx⁻¹ * ((z + Rx * d) - z) := by rw [hsig]
      _ = (Rx⁻¹ * Rx) * d := by ring
      _ = 1 * d := by rw [hmul]
      _ = d := one_mul d
  rw [hcoeff]

end GLV4DEcrecover

section BatchECDSA

variable {r : ℕ} [Fact r.Prime]
variable {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **Randomized batch ECDSA verification completeness**:
if every signature `i < N` satisfies `s i • R i = z i • G + Rx i • Q i`, then for
ANY weight vector `w : ℕ → ZMod r`, the randomized linear-combination check passes. -/
theorem batch_ecdsa_completeness (N : ℕ) (G : E)
    (R Q : ℕ → E) (s z Rx w : ℕ → ZMod r)
    (hvalid : ∀ i ∈ Finset.range N, s i • R i = z i • G + Rx i • Q i) :
    (∑ i ∈ Finset.range N, (w i * s i) • R i) =
      (∑ i ∈ Finset.range N, w i * z i) • G +
      (∑ i ∈ Finset.range N, (w i * Rx i) • Q i) := by
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [mul_smul, hvalid i hi, smul_add, smul_smul, smul_smul]

/-- **Randomized batch ECDSA single-fault detection soundness**:
if exactly one index `i₀ < N` is corrupted (`s i₀ • R i₀ ≠ z i₀ • G + Rx i₀ • Q i₀`)
while all other `i ∈ Finset.range N \ {i₀}` are valid, then for EVERY nonzero weight
`w i₀ ≠ 0` in `ZMod r`, the batch verification equation strictly fails. -/
theorem batch_ecdsa_single_fault_soundness (N i0 : ℕ) (hi0 : i0 ∈ Finset.range N)
    (G : E) (R Q : ℕ → E) (s z Rx w : ℕ → ZMod r)
    (hother : ∀ i ∈ Finset.range N, i ≠ i0 → s i • R i = z i • G + Rx i • Q i)
    (hfault : s i0 • R i0 ≠ z i0 • G + Rx i0 • Q i0)
    (hw0 : w i0 ≠ 0) :
    (∑ i ∈ Finset.range N, (w i * s i) • R i) ≠
      (∑ i ∈ Finset.range N, w i * z i) • G +
      (∑ i ∈ Finset.range N, (w i * Rx i) • Q i) := by
  intro heq
  rw [Finset.sum_smul, ← Finset.sum_add_distrib] at heq
  have hdiff_zero :
      (∑ i ∈ Finset.range N, ((w i * s i) • R i - ((w i * z i) • G + (w i * Rx i) • Q i))) = 0 := by
    rw [Finset.sum_sub_distrib, heq, sub_self]
  have hsingle :
      (∑ i ∈ Finset.range N, ((w i * s i) • R i - ((w i * z i) • G + (w i * Rx i) • Q i))) =
      (w i0 * s i0) • R i0 - ((w i0 * z i0) • G + (w i0 * Rx i0) • Q i0) := by
    refine Finset.sum_eq_single i0 ?_ ?_
    · intro i hi hne
      rw [mul_smul, hother i hi hne, smul_add, smul_smul, smul_smul, sub_self]
    · intro hnot; exact (hnot hi0).elim
  rw [hsingle] at hdiff_zero
  have hterm : w i0 • (s i0 • R i0 - (z i0 • G + Rx i0 • Q i0)) = 0 := by
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
    exact hdiff_zero
  have hmul : (w i0)⁻¹ • (w i0 • (s i0 • R i0 - (z i0 • G + Rx i0 • Q i0))) = 0 := by
    rw [hterm, smul_zero]
  rw [smul_smul, inv_mul_cancel₀ hw0, one_smul] at hmul
  exact hfault (sub_eq_zero.mp hmul)

end BatchECDSA

end GlvEcrecoverBatch
