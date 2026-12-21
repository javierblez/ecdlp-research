import Mathlib

/-!
# T-2577: Zheng (CRYPTO 1997) Elliptic-Curve Signcryption (SDSS1 & SDSS2) —
#         CDH Confidentiality, Forking Unforgeability, & Judge Non-Repudiation

Standalone Lean 4 + Mathlib formalization over an arbitrary prime-order
elliptic-curve group `G` (`r` prime, `r • P = 0`, `P ≠ 0`), using strictly
core axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`:

1. **Prime-Order Group Core (`Section 1`)**:
   - `ecMul` laws (`ecMul_zero`, `ecMul_one`, `nsmul_mod_eq`, `ecMul_add`,
     `ecMul_mul`, `ecMul_neg`, `ecMul_sub`, `ecMul_eq_zero_iff`, `ecMul_injective`).
2. **Zheng SDSS1 & SDSS2 Completeness, Ephemeral Reconstruction, & Scalar Binding (`Section 2`)**:
   - SDSS1 (`s = v * (h + xA)⁻¹`) and SDSS2 (`s = v * (1 + xA * h)⁻¹`):
     receiver unsigncryption completeness (`sdss1_unsigncrypt_complete`,
     `sdss2_unsigncrypt_complete`), public ephemeral reconstruction `R = [v]P`
     (`sdss1_ephemeral_reconstruct`, `sdss2_ephemeral_reconstruct`), and unique
     scalar binding (`sdss1_unique_scalar_binding`, `sdss2_unique_scalar_binding`).
3. **Constructive Forking Unforgeability (`Section 3`)**:
   - From any two distinct-hash signcryptexts `(h₁, s₁)` and `(h₂, s₂)` (`h₁ ≠ h₂`,
     `s₁ ≠ 0`) sharing the same ephemeral point `R` OR the same receiver key `K`
     (with `xB ≠ 0`), constructive extraction recovers sender secret `xA` satisfying
     `[xA]P = YA` for BOTH SDSS1 (`sdss1_fork_extract_from_R`,
     `sdss1_fork_extract_from_K`) and SDSS2 (`sdss2_fork_extract_from_R`,
     `sdss2_fork_extract_from_K`).
4. **CDH Confidentiality Bridge & Exact Zero-TVD OTP Masking in `ℚ` (`Section 4`)**:
   - Exact CDH bridge `K = [v]YB = [xB]R` (`cdh_bridge_eq`,
     `sdss1_cdh_key_bridge`, `sdss2_cdh_key_bridge`).
   - Exact rational OTP perfect secrecy and zero total-variation distance in `ℚ`
     (`otp_prob_eq_inv_r`, `otp_perfect_secrecy_pointwise`, `otp_zero_tvd`).
5. **Third-Party Judge Non-Repudiation Verification Without `xB` (`Section 5`)**:
   - Judge verification equations for SDSS1 and SDSS2 (`judgeVerifySDSS1`,
     `judgeVerifySDSS2`), completeness without revealing `xB`
     (`judge_sdss1_complete`, `judge_sdss2_complete`), Chaum-Pedersen DLEQ
     special-soundness extraction (`judge_dleq_fork_sound`), and judge-to-receiver
     non-repudiation soundness (`judge_sdss1_sound`, `judge_sdss2_sound`).
-/

namespace ZhengSigncryption

-- ============================================================================
-- Section 1: Prime-Order Elliptic-Curve Group Core
-- ============================================================================

section GroupCore

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` on an additive group `G`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  simp [ecMul, ZMod.val_one]

omit [Fact r.Prime] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  have hdiv := Nat.div_add_mod m r
  calc (m % r) • Q = (r * (m / r)) • Q + (m % r) • Q := by
        rw [mul_nsmul, hord, nsmul_zero, zero_add]
    _ = (r * (m / r) + m % r) • Q := (add_nsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  simp only [ecMul, ZMod.val_add]
  rw [nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  simp only [ecMul, ZMod.val_mul]
  rw [nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -ecMul a Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord, ecMul_neg Q hord, ← sub_eq_add_neg]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
    have hlt : a.val < r := ZMod.val_lt a
    have hcop : Nat.Coprime a.val r :=
      ((Fact.out : r.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
    have hbez := Nat.gcd_eq_gcd_ab a.val r
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hz1 : (a.val : ℤ) • P = 0 := by rw [natCast_zsmul]; exact h
    have hz2 : (r : ℤ) • P = 0 := by rw [natCast_zsmul]; exact hord
    have hP0 : P = 0 := by
      calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((a.val : ℤ) * Nat.gcdA a.val r + (r : ℤ) * Nat.gcdB a.val r) • P := by rw [← hbez]
        _ = (Nat.gcdA a.val r) • ((a.val : ℤ) • P) + (Nat.gcdB a.val r) • ((r : ℤ) • P) := by
              rw [add_zsmul, mul_comm _ (Nat.gcdA _ _), mul_zsmul,
                  mul_comm _ (Nat.gcdB _ _), mul_zsmul]
        _ = 0 := by rw [hz1, hz2, smul_zero, smul_zero, add_zero]
    exact hP hP0
  · rintro rfl
    exact ecMul_zero P

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord a b, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

omit [Fact r.Prime] in
/-- Scalar multiplication distributes over point addition when points have order dividing `r`. -/
theorem ecMul_add_point (A B : G) (a : ZMod r) :
    ecMul a (A + B) = ecMul a A + ecMul a B := by
  simp only [ecMul, smul_add]

omit [Fact r.Prime] in
/-- Order-dividing closure under `ecMul` and addition. -/
theorem order_ecMul (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm, mul_nsmul, hord, nsmul_zero]

omit [Fact r.Prime] in
theorem order_add (A B : G) (hA : r • A = 0) (hB : r • B = 0) :
    r • (A + B) = 0 := by
  rw [smul_add, hA, hB, add_zero]

/-- Cancellation of a nonzero scalar factor `xB ≠ 0` on `r`-torsion group elements. -/
theorem ecMul_left_cancel_point (A B : G) (hA : r • A = 0) (hB : r • B = 0)
    (c : ZMod r) (hc : c ≠ 0) (heq : ecMul c A = ecMul c B) :
    A = B := by
  calc A = ecMul 1 A := (ecMul_one A).symm
    _ = ecMul (c⁻¹ * c) A := by rw [inv_mul_cancel₀ hc]
    _ = ecMul c⁻¹ (ecMul c A) := ecMul_mul A hA c⁻¹ c
    _ = ecMul c⁻¹ (ecMul c B) := by rw [heq]
    _ = ecMul (c⁻¹ * c) B := (ecMul_mul B hB c⁻¹ c).symm
    _ = ecMul 1 B := by rw [inv_mul_cancel₀ hc]
    _ = B := ecMul_one B

end GroupCore

-- ============================================================================
-- Section 2: Zheng (CRYPTO 1997) SDSS1 & SDSS2 Signcryption Completeness,
--            Ephemeral Reconstruction, and Unique Scalar Binding
-- ============================================================================

section ZhengSDSS

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- SDSS1 signature scalar: `s = v * (h + xA)⁻¹ (mod r)`. -/
def sdss1SignScalar (v h xA : ZMod r) : ZMod r :=
  v * (h + xA)⁻¹

/-- SDSS1 public ephemeral reconstruction: `R = [s](YA + [h]P)`. -/
def sdss1ReconstructR (P YA : G) (h s : ZMod r) : G :=
  ecMul s (YA + ecMul h P)

/-- SDSS1 receiver unsigncryption key recovery: `K = [s * xB](YA + [h]P)`. -/
def sdss1UnsigncryptK (P YA : G) (xB h s : ZMod r) : G :=
  ecMul (s * xB) (YA + ecMul h P)

/-- SDSS2 signature scalar: `s = v * (1 + xA * h)⁻¹ (mod r)`. -/
def sdss2SignScalar (v h xA : ZMod r) : ZMod r :=
  v * (1 + xA * h)⁻¹

/-- SDSS2 public ephemeral reconstruction: `R = [s](P + [h]YA)`. -/
def sdss2ReconstructR (P YA : G) (h s : ZMod r) : G :=
  ecMul s (P + ecMul h YA)

/-- SDSS2 receiver unsigncryption key recovery: `K = [s * xB](P + [h]YA)`. -/
def sdss2UnsigncryptK (P YA : G) (xB h s : ZMod r) : G :=
  ecMul (s * xB) (P + ecMul h YA)

/-- **SDSS1 ephemeral reconstruction**: `sdss1ReconstructR P ([xA]P) h (v * (h + xA)⁻¹) = [v]P`. -/
theorem sdss1_ephemeral_reconstruct (P : G) (hordP : r • P = 0)
    (xA v h : ZMod r) (hden : h + xA ≠ 0) :
    sdss1ReconstructR P (ecMul xA P) h (sdss1SignScalar v h xA) = ecMul v P := by
  unfold sdss1ReconstructR sdss1SignScalar
  rw [← ecMul_add P hordP xA h, ← ecMul_mul P hordP]
  congr 1
  rw [add_comm xA h, mul_assoc, inv_mul_cancel₀ hden, mul_one]

/-- **SDSS1 unsigncryption completeness**:
    Bob recovers the exact shared ephemeral key `K = [v]YB = [v * xB]P`. -/
theorem sdss1_unsigncrypt_complete (P : G) (hordP : r • P = 0)
    (xA xB v h : ZMod r) (hden : h + xA ≠ 0) :
    sdss1UnsigncryptK P (ecMul xA P) xB h (sdss1SignScalar v h xA) =
      ecMul v (ecMul xB P) := by
  unfold sdss1UnsigncryptK
  have hordQ : r • (ecMul xA P + ecMul h P) = 0 :=
    order_add _ _ (order_ecMul P hordP xA) (order_ecMul P hordP h)
  rw [mul_comm (sdss1SignScalar v h xA) xB, ecMul_mul _ hordQ xB]
  change ecMul xB (sdss1ReconstructR P (ecMul xA P) h (sdss1SignScalar v h xA)) =
    ecMul v (ecMul xB P)
  rw [sdss1_ephemeral_reconstruct P hordP xA v h hden, ← ecMul_mul P hordP,
      ← ecMul_mul P hordP, mul_comm]

/-- **SDSS1 unique scalar binding**:
    for fixed `(xA, v, h)` with `h + xA ≠ 0`, `s = v * (h + xA)⁻¹` is the unique
    scalar satisfying `sdss1ReconstructR P ([xA]P) h s = [v]P`. -/
theorem sdss1_unique_scalar_binding (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (xA v h s : ZMod r) (hden : h + xA ≠ 0) :
    sdss1ReconstructR P (ecMul xA P) h s = ecMul v P ↔ s = sdss1SignScalar v h xA := by
  constructor
  · intro heq
    unfold sdss1ReconstructR at heq
    rw [← ecMul_add P hordP xA h, ← ecMul_mul P hordP] at heq
    have hsc : s * (xA + h) = v := ecMul_injective P hordP hP heq
    unfold sdss1SignScalar
    calc s = s * ((h + xA) * (h + xA)⁻¹) := by rw [mul_inv_cancel₀ hden, mul_one]
      _ = (s * (xA + h)) * (h + xA)⁻¹ := by ring
      _ = v * (h + xA)⁻¹ := by rw [hsc]
  · rintro rfl
    exact sdss1_ephemeral_reconstruct P hordP xA v h hden

/-- **SDSS2 ephemeral reconstruction**: `sdss2ReconstructR P ([xA]P) h (v * (1 + xA * h)⁻¹) = [v]P`. -/
theorem sdss2_ephemeral_reconstruct (P : G) (hordP : r • P = 0)
    (xA v h : ZMod r) (hden : 1 + xA * h ≠ 0) :
    sdss2ReconstructR P (ecMul xA P) h (sdss2SignScalar v h xA) = ecMul v P := by
  unfold sdss2ReconstructR sdss2SignScalar
  have hP1 : P + ecMul h (ecMul xA P) = ecMul (1 + xA * h) P := by
    rw [← ecMul_mul P hordP h xA, mul_comm h xA, ecMul_add P hordP 1 (xA * h), ecMul_one]
  rw [hP1, ← ecMul_mul P hordP, mul_assoc, inv_mul_cancel₀ hden, mul_one]

/-- **SDSS2 unsigncryption completeness**:
    Bob recovers the exact shared ephemeral key `K = [v]YB = [v * xB]P`. -/
theorem sdss2_unsigncrypt_complete (P : G) (hordP : r • P = 0)
    (xA xB v h : ZMod r) (hden : 1 + xA * h ≠ 0) :
    sdss2UnsigncryptK P (ecMul xA P) xB h (sdss2SignScalar v h xA) =
      ecMul v (ecMul xB P) := by
  unfold sdss2UnsigncryptK
  have hordQ : r • (P + ecMul h (ecMul xA P)) = 0 :=
    order_add _ _ hordP (order_ecMul _ (order_ecMul P hordP xA) h)
  rw [mul_comm (sdss2SignScalar v h xA) xB, ecMul_mul _ hordQ xB]
  change ecMul xB (sdss2ReconstructR P (ecMul xA P) h (sdss2SignScalar v h xA)) =
    ecMul v (ecMul xB P)
  rw [sdss2_ephemeral_reconstruct P hordP xA v h hden, ← ecMul_mul P hordP,
      ← ecMul_mul P hordP, mul_comm]

/-- **SDSS2 unique scalar binding**:
    for fixed `(xA, v, h)` with `1 + xA * h ≠ 0`, `s = v * (1 + xA * h)⁻¹` is the
    unique scalar satisfying `sdss2ReconstructR P ([xA]P) h s = [v]P`. -/
theorem sdss2_unique_scalar_binding (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (xA v h s : ZMod r) (hden : 1 + xA * h ≠ 0) :
    sdss2ReconstructR P (ecMul xA P) h s = ecMul v P ↔ s = sdss2SignScalar v h xA := by
  constructor
  · intro heq
    unfold sdss2ReconstructR at heq
    have hP1 : P + ecMul h (ecMul xA P) = ecMul (1 + xA * h) P := by
      rw [← ecMul_mul P hordP h xA, mul_comm h xA, ecMul_add P hordP 1 (xA * h), ecMul_one]
    rw [hP1, ← ecMul_mul P hordP] at heq
    have hsc : s * (1 + xA * h) = v := ecMul_injective P hordP hP heq
    unfold sdss2SignScalar
    calc s = s * ((1 + xA * h) * (1 + xA * h)⁻¹) := by rw [mul_inv_cancel₀ hden, mul_one]
      _ = (s * (1 + xA * h)) * (1 + xA * h)⁻¹ := by ring
      _ = v * (1 + xA * h)⁻¹ := by rw [hsc]
  · rintro rfl
    exact sdss2_ephemeral_reconstruct P hordP xA v h hden

end ZhengSDSS

-- ============================================================================
-- Section 3: Constructive Forking Unforgeability for SDSS1 & SDSS2
-- ============================================================================

section ForkingUnforgeability

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- Explicit SDSS1 forking extractor for sender secret `xA`. -/
def sdss1ForkExtractor (h₁ s₁ h₂ s₂ : ZMod r) : ZMod r :=
  (s₂ * h₂ - s₁ * h₁) * (s₁ - s₂)⁻¹

/-- Explicit SDSS2 forking extractor for sender secret `xA`. -/
def sdss2ForkExtractor (h₁ s₁ h₂ s₂ : ZMod r) : ZMod r :=
  (s₂ - s₁) * (s₁ * h₁ - s₂ * h₂)⁻¹

/-- **SDSS1 constructive forking extraction from shared ephemeral `R`**:
    any two distinct-hash signcryptexts `(h₁, s₁)` and `(h₂, s₂)` (`h₁ ≠ h₂`, `s₁ ≠ 0`)
    producing the same ephemeral `R` necessarily have `s₁ ≠ s₂` and extract `xA`
    satisfying `[xA]P = YA`. -/
theorem sdss1_fork_extract_from_R (P YA : G)
    (hordP : r • P = 0) (hP : P ≠ 0) (hordYA : r • YA = 0)
    (h₁ s₁ h₂ s₂ : ZMod r) (hh : h₁ ≠ h₂) (hs₁ : s₁ ≠ 0)
    (hfork : sdss1ReconstructR P YA h₁ s₁ = sdss1ReconstructR P YA h₂ s₂) :
    s₁ ≠ s₂ ∧ ecMul (sdss1ForkExtractor h₁ s₁ h₂ s₂) P = YA := by
  unfold sdss1ReconstructR at hfork
  rw [ecMul_add_point, ecMul_add_point, ← ecMul_mul P hordP s₁ h₁,
      ← ecMul_mul P hordP s₂ h₂] at hfork
  have hrel : ecMul (s₁ - s₂) YA = ecMul (s₂ * h₂ - s₁ * h₁) P := by
    rw [ecMul_sub YA hordYA s₁ s₂, ecMul_sub P hordP (s₂ * h₂) (s₁ * h₁)]
    have h0 : (ecMul s₁ YA + ecMul (s₁ * h₁) P) - ecMul s₂ YA - ecMul (s₁ * h₁) P =
        (ecMul s₂ YA + ecMul (s₂ * h₂) P) - ecMul s₂ YA - ecMul (s₁ * h₁) P := by rw [hfork]
    abel_nf at h0 ⊢
    exact h0
  have hsne : s₁ ≠ s₂ := by
    intro heq
    subst heq
    rw [sub_self, ecMul_zero] at hrel
    have hsc0 : s₁ * h₂ - s₁ * h₁ = 0 :=
      (ecMul_eq_zero_iff P hordP hP _).mp hrel.symm
    have hfac : s₁ * (h₂ - h₁) = 0 := by linear_combination hsc0
    rcases mul_eq_zero.mp hfac with h0 | hdiff0
    · exact hs₁ h0
    · exact hh (sub_eq_zero.mp hdiff0).symm
  have hdiff : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hsne
  refine ⟨hsne, ?_⟩
  unfold sdss1ForkExtractor
  calc ecMul ((s₂ * h₂ - s₁ * h₁) * (s₁ - s₂)⁻¹) P
      = ecMul ((s₁ - s₂)⁻¹ * (s₂ * h₂ - s₁ * h₁)) P := by rw [mul_comm]
    _ = ecMul (s₁ - s₂)⁻¹ (ecMul (s₂ * h₂ - s₁ * h₁) P) := ecMul_mul P hordP _ _
    _ = ecMul (s₁ - s₂)⁻¹ (ecMul (s₁ - s₂) YA) := by rw [← hrel]
    _ = ecMul ((s₁ - s₂)⁻¹ * (s₁ - s₂)) YA := (ecMul_mul YA hordYA _ _).symm
    _ = ecMul 1 YA := by rw [inv_mul_cancel₀ hdiff]
    _ = YA := ecMul_one YA

/-- **SDSS1 constructive forking extraction from shared receiver key `K`**:
    whenever Bob's secret `xB ≠ 0`, two distinct-hash signcryptexts sharing `K`
    share `R` and extract sender secret `xA` with `[xA]P = YA`. -/
theorem sdss1_fork_extract_from_K (P YA : G)
    (hordP : r • P = 0) (hP : P ≠ 0) (hordYA : r • YA = 0)
    (xB : ZMod r) (hxB : xB ≠ 0)
    (h₁ s₁ h₂ s₂ : ZMod r) (hh : h₁ ≠ h₂) (hs₁ : s₁ ≠ 0)
    (hforkK : sdss1UnsigncryptK P YA xB h₁ s₁ = sdss1UnsigncryptK P YA xB h₂ s₂) :
    s₁ ≠ s₂ ∧ ecMul (sdss1ForkExtractor h₁ s₁ h₂ s₂) P = YA := by
  have hord1 : r • (YA + ecMul h₁ P) = 0 := order_add _ _ hordYA (order_ecMul P hordP h₁)
  have hord2 : r • (YA + ecMul h₂ P) = 0 := order_add _ _ hordYA (order_ecMul P hordP h₂)
  unfold sdss1UnsigncryptK at hforkK
  rw [mul_comm s₁ xB, mul_comm s₂ xB, ecMul_mul _ hord1 xB s₁, ecMul_mul _ hord2 xB s₂] at hforkK
  have hforkR : sdss1ReconstructR P YA h₁ s₁ = sdss1ReconstructR P YA h₂ s₂ :=
    ecMul_left_cancel_point _ _ (order_ecMul _ hord1 s₁) (order_ecMul _ hord2 s₂) xB hxB hforkK
  exact sdss1_fork_extract_from_R P YA hordP hP hordYA h₁ s₁ h₂ s₂ hh hs₁ hforkR

/-- **SDSS2 constructive forking extraction from shared ephemeral `R`**:
    any two distinct-hash signcryptexts `(h₁, s₁)` and `(h₂, s₂)` (`h₁ ≠ h₂`, `s₁ ≠ 0`)
    producing the same ephemeral `R` necessarily have `s₁ * h₁ ≠ s₂ * h₂` and extract
    `xA` satisfying `[xA]P = YA`. -/
theorem sdss2_fork_extract_from_R (P YA : G)
    (hordP : r • P = 0) (hP : P ≠ 0) (hordYA : r • YA = 0)
    (h₁ s₁ h₂ s₂ : ZMod r) (hh : h₁ ≠ h₂) (hs₁ : s₁ ≠ 0)
    (hfork : sdss2ReconstructR P YA h₁ s₁ = sdss2ReconstructR P YA h₂ s₂) :
    s₁ * h₁ ≠ s₂ * h₂ ∧ ecMul (sdss2ForkExtractor h₁ s₁ h₂ s₂) P = YA := by
  unfold sdss2ReconstructR at hfork
  rw [ecMul_add_point, ecMul_add_point, ← ecMul_mul YA hordYA s₁ h₁,
      ← ecMul_mul YA hordYA s₂ h₂] at hfork
  have hrel : ecMul (s₁ * h₁ - s₂ * h₂) YA = ecMul (s₂ - s₁) P := by
    rw [ecMul_sub YA hordYA (s₁ * h₁) (s₂ * h₂), ecMul_sub P hordP s₂ s₁]
    have h0 : (ecMul s₁ P + ecMul (s₁ * h₁) YA) - ecMul s₁ P - ecMul (s₂ * h₂) YA =
        (ecMul s₂ P + ecMul (s₂ * h₂) YA) - ecMul s₁ P - ecMul (s₂ * h₂) YA := by rw [hfork]
    abel_nf at h0 ⊢
    exact h0
  have hshne : s₁ * h₁ ≠ s₂ * h₂ := by
    intro heq
    rw [heq, sub_self, ecMul_zero] at hrel
    have hs21 : s₂ - s₁ = 0 := (ecMul_eq_zero_iff P hordP hP _).mp hrel.symm
    have hs12 : s₁ = s₂ := (sub_eq_zero.mp hs21).symm
    rw [hs12] at heq
    have hfac : s₂ * (h₁ - h₂) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hs20 | hdiff0
    · exact hs₁ (hs12.trans hs20)
    · exact hh (sub_eq_zero.mp hdiff0)
  have hdiff : s₁ * h₁ - s₂ * h₂ ≠ 0 := sub_ne_zero.mpr hshne
  refine ⟨hshne, ?_⟩
  unfold sdss2ForkExtractor
  calc ecMul ((s₂ - s₁) * (s₁ * h₁ - s₂ * h₂)⁻¹) P
      = ecMul ((s₁ * h₁ - s₂ * h₂)⁻¹ * (s₂ - s₁)) P := by rw [mul_comm]
    _ = ecMul (s₁ * h₁ - s₂ * h₂)⁻¹ (ecMul (s₂ - s₁) P) := ecMul_mul P hordP _ _
    _ = ecMul (s₁ * h₁ - s₂ * h₂)⁻¹ (ecMul (s₁ * h₁ - s₂ * h₂) YA) := by rw [← hrel]
    _ = ecMul ((s₁ * h₁ - s₂ * h₂)⁻¹ * (s₁ * h₁ - s₂ * h₂)) YA := (ecMul_mul YA hordYA _ _).symm
    _ = ecMul 1 YA := by rw [inv_mul_cancel₀ hdiff]
    _ = YA := ecMul_one YA

/-- **SDSS2 constructive forking extraction from shared receiver key `K`**:
    whenever Bob's secret `xB ≠ 0`, two distinct-hash signcryptexts sharing `K`
    share `R` and extract sender secret `xA` with `[xA]P = YA`. -/
theorem sdss2_fork_extract_from_K (P YA : G)
    (hordP : r • P = 0) (hP : P ≠ 0) (hordYA : r • YA = 0)
    (xB : ZMod r) (hxB : xB ≠ 0)
    (h₁ s₁ h₂ s₂ : ZMod r) (hh : h₁ ≠ h₂) (hs₁ : s₁ ≠ 0)
    (hforkK : sdss2UnsigncryptK P YA xB h₁ s₁ = sdss2UnsigncryptK P YA xB h₂ s₂) :
    s₁ * h₁ ≠ s₂ * h₂ ∧ ecMul (sdss2ForkExtractor h₁ s₁ h₂ s₂) P = YA := by
  have hord1 : r • (P + ecMul h₁ YA) = 0 := order_add _ _ hordP (order_ecMul YA hordYA h₁)
  have hord2 : r • (P + ecMul h₂ YA) = 0 := order_add _ _ hordP (order_ecMul YA hordYA h₂)
  unfold sdss2UnsigncryptK at hforkK
  rw [mul_comm s₁ xB, mul_comm s₂ xB, ecMul_mul _ hord1 xB s₁, ecMul_mul _ hord2 xB s₂] at hforkK
  have hforkR : sdss2ReconstructR P YA h₁ s₁ = sdss2ReconstructR P YA h₂ s₂ :=
    ecMul_left_cancel_point _ _ (order_ecMul _ hord1 s₁) (order_ecMul _ hord2 s₂) xB hxB hforkK
  exact sdss2_fork_extract_from_R P YA hordP hP hordYA h₁ s₁ h₂ s₂ hh hs₁ hforkR

/-- Exact recovery of the true scalar `xA` for SDSS1 when `YA = [xA]P`. -/
theorem sdss1_fork_recovers_exact_xA (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (xA xB : ZMod r) (hxB : xB ≠ 0) (h₁ s₁ h₂ s₂ : ZMod r) (hh : h₁ ≠ h₂) (hs₁ : s₁ ≠ 0)
    (hforkK : sdss1UnsigncryptK P (ecMul xA P) xB h₁ s₁ =
      sdss1UnsigncryptK P (ecMul xA P) xB h₂ s₂) :
    sdss1ForkExtractor h₁ s₁ h₂ s₂ = xA := by
  have h := (sdss1_fork_extract_from_K P (ecMul xA P) hordP hP
    (order_ecMul P hordP xA) xB hxB h₁ s₁ h₂ s₂ hh hs₁ hforkK).2
  exact ecMul_injective P hordP hP h

/-- Exact recovery of the true scalar `xA` for SDSS2 when `YA = [xA]P`. -/
theorem sdss2_fork_recovers_exact_xA (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (xA xB : ZMod r) (hxB : xB ≠ 0) (h₁ s₁ h₂ s₂ : ZMod r) (hh : h₁ ≠ h₂) (hs₁ : s₁ ≠ 0)
    (hforkK : sdss2UnsigncryptK P (ecMul xA P) xB h₁ s₁ =
      sdss2UnsigncryptK P (ecMul xA P) xB h₂ s₂) :
    sdss2ForkExtractor h₁ s₁ h₂ s₂ = xA := by
  have h := (sdss2_fork_extract_from_K P (ecMul xA P) hordP hP
    (order_ecMul P hordP xA) xB hxB h₁ s₁ h₂ s₂ hh hs₁ hforkK).2
  exact ecMul_injective P hordP hP h

end ForkingUnforgeability

-- ============================================================================
-- Section 4: CDH Confidentiality Bridge & Exact Zero-TVD OTP Masking in ℚ
-- ============================================================================

section CDHAndOTP

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- **CDH confidentiality bridge**: `K = [v]YB = [xB]R = [v * xB]P` where `R = [v]P`, `YB = [xB]P`. -/
theorem cdh_bridge_eq (P : G) (hordP : r • P = 0) (v xB : ZMod r) :
    ecMul v (ecMul xB P) = ecMul xB (ecMul v P) ∧
      ecMul xB (ecMul v P) = ecMul (v * xB) P := by
  constructor
  · rw [← ecMul_mul P hordP v xB, ← ecMul_mul P hordP xB v, mul_comm]
  · rw [← ecMul_mul P hordP xB v, mul_comm]

/-- **SDSS1 CDH key bridge**: recovering `K` from `(P, YA, YB, h, s)` is identical to
    solving `CDH(P, R, YB)` where `R = sdss1ReconstructR P YA h s` is publicly computable. -/
theorem sdss1_cdh_key_bridge (P YA : G) (hordP : r • P = 0) (hordYA : r • YA = 0)
    (xB h s : ZMod r) :
    sdss1UnsigncryptK P YA xB h s = ecMul xB (sdss1ReconstructR P YA h s) := by
  unfold sdss1UnsigncryptK sdss1ReconstructR
  have hordQ : r • (YA + ecMul h P) = 0 := order_add _ _ hordYA (order_ecMul P hordP h)
  rw [mul_comm s xB, ecMul_mul _ hordQ xB s]

/-- **SDSS2 CDH key bridge**: recovering `K` from `(P, YA, YB, h, s)` is identical to
    solving `CDH(P, R, YB)` where `R = sdss2ReconstructR P YA h s` is publicly computable. -/
theorem sdss2_cdh_key_bridge (P YA : G) (hordP : r • P = 0) (hordYA : r • YA = 0)
    (xB h s : ZMod r) :
    sdss2UnsigncryptK P YA xB h s = ecMul xB (sdss2ReconstructR P YA h s) := by
  unfold sdss2UnsigncryptK sdss2ReconstructR
  have hordQ : r • (P + ecMul h YA) = 0 := order_add _ _ hordP (order_ecMul YA hordYA h)
  rw [mul_comm s xB, ecMul_mul _ hordQ xB s]

/-- Additive one-time-pad encryption on `ZMod r`: `c = m + k`. -/
def otpEnc (m k : ZMod r) : ZMod r := m + k

/-- Additive one-time-pad decryption on `ZMod r`: `m = c - k`. -/
def otpDec (c k : ZMod r) : ZMod r := c - k

theorem otp_dec_enc (m k : ZMod r) : otpDec (otpEnc m k) k = m := by
  unfold otpDec otpEnc; ring

/-- Decidable predicate: key `k` encrypts message `m` to ciphertext `c`. -/
abbrev isOtpHit (m c k : ZMod r) : Prop := otpEnc m k = c

/-- Exact rational ciphertext probability mass `Pr_k[m + k = c]` in `ℚ`. -/
def otpProb (m c : ZMod r) : ℚ :=
  ((Finset.univ.filter (isOtpHit m c)).card : ℚ) / (r : ℚ)

/-- Exact uniform ciphertext probability `otpProb m c = 1 / r` for every `(m, c)`. -/
theorem otp_prob_eq_inv_r (m c : ZMod r) : otpProb m c = 1 / (r : ℚ) := by
  unfold otpProb
  have hfilt : Finset.univ.filter (isOtpHit m c) = {c - m} := by
    ext k
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, isOtpHit, otpEnc]
    constructor
    · intro h; linear_combination h
    · rintro rfl; ring
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- Exact pointwise perfect secrecy in `ℚ`: `otpProb m₀ c = otpProb m₁ c`. -/
theorem otp_perfect_secrecy_pointwise (m₀ m₁ c : ZMod r) :
    otpProb m₀ c = otpProb m₁ c := by
  rw [otp_prob_eq_inv_r, otp_prob_eq_inv_r]

/-- **Exact Zero-TVD Symmetric OTP Masking in `ℚ`**:
    for any two plaintexts `m₀, m₁ : ZMod r`, the total variation distance between
    their encrypted ciphertext distributions is identically `0 : ℚ`. -/
theorem otp_zero_tvd (m₀ m₁ : ZMod r) :
    (1 / 2 : ℚ) * ∑ c : ZMod r, |otpProb m₀ c - otpProb m₁ c| = 0 := by
  have hzero : ∀ c ∈ (Finset.univ : Finset (ZMod r)), |otpProb m₀ c - otpProb m₁ c| = 0 := by
    intro c _
    rw [otp_perfect_secrecy_pointwise m₀ m₁ c, sub_self, abs_zero]
  rw [Finset.sum_eq_zero hzero, mul_zero]

end CDHAndOTP

-- ============================================================================
-- Section 5: Third-Party Judge Non-Repudiation Verification Without `xB`
-- ============================================================================

section JudgeNonRepudiation

variable {r : ℕ} [Fact r.Prime] {G : Type*} [AddCommGroup G]

/-- Chaum-Pedersen DLEQ verification pair for `log_P(YB) = log_R(K)` without revealing `xB`:
    checks `([z]P + [e]YB, [z]R + [e]K) = (T₁, T₂)`. -/
def dleqVerify (P YB R K T₁ T₂ : G) (z e : ZMod r) : Prop :=
  ecMul z P + ecMul e YB = T₁ ∧ ecMul z R + ecMul e K = T₂

/-- **Judge DLEQ completeness**: Bob proves `K = [xB]R` with nonce `w` and `z = w - e * xB`
    without revealing `xB`. -/
theorem judge_dleq_complete (P R : G) (hordP : r • P = 0) (hordR : r • R = 0)
    (xB w e : ZMod r) :
    dleqVerify P (ecMul xB P) R (ecMul xB R) (ecMul w P) (ecMul w R) (w - e * xB) e := by
  unfold dleqVerify
  constructor
  · rw [← ecMul_mul P hordP e xB, ← ecMul_add P hordP]; congr 1; ring
  · rw [← ecMul_mul R hordR e xB, ← ecMul_add R hordR]; congr 1; ring

/-- **Judge DLEQ special-soundness forking extraction**:
    two accepting Chaum-Pedersen transcripts `(z₁, e₁)` and `(z₂, e₂)` (`e₁ ≠ e₂`)
    for the same commitments `(T₁, T₂)` constructively extract `xB` proving BOTH
    `[xB]P = YB` and `[xB]R = K`. -/
theorem judge_dleq_fork_sound (P YB R K T₁ T₂ : G)
    (hordP : r • P = 0) (hordYB : r • YB = 0) (hordR : r • R = 0) (hordK : r • K = 0)
    (z₁ z₂ e₁ e₂ : ZMod r) (hne : e₁ ≠ e₂)
    (hv₁ : dleqVerify P YB R K T₁ T₂ z₁ e₁)
    (hv₂ : dleqVerify P YB R K T₁ T₂ z₂ e₂) :
    let xB := (z₁ - z₂) * (e₂ - e₁)⁻¹
    ecMul xB P = YB ∧ ecMul xB R = K := by
  have hdiff : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have extract : ∀ (B Q : G), r • B = 0 → r • Q = 0 →
      ecMul z₁ B + ecMul e₁ Q = ecMul z₂ B + ecMul e₂ Q →
      ecMul ((z₁ - z₂) * (e₂ - e₁)⁻¹) B = Q := by
    intro B Q hordB hordQ heq
    have hsub : ecMul (z₁ - z₂) B = ecMul (e₂ - e₁) Q := by
      rw [ecMul_sub B hordB z₁ z₂, ecMul_sub Q hordQ e₂ e₁]
      have h0 : (ecMul z₁ B + ecMul e₁ Q) - ecMul z₂ B - ecMul e₁ Q =
          (ecMul z₂ B + ecMul e₂ Q) - ecMul z₂ B - ecMul e₁ Q := by rw [heq]
      abel_nf at h0 ⊢
      exact h0
    calc ecMul ((z₁ - z₂) * (e₂ - e₁)⁻¹) B
        = ecMul ((e₂ - e₁)⁻¹ * (z₁ - z₂)) B := by rw [mul_comm]
      _ = ecMul (e₂ - e₁)⁻¹ (ecMul (z₁ - z₂) B) := ecMul_mul B hordB _ _
      _ = ecMul (e₂ - e₁)⁻¹ (ecMul (e₂ - e₁) Q) := by rw [hsub]
      _ = ecMul ((e₂ - e₁)⁻¹ * (e₂ - e₁)) Q := (ecMul_mul Q hordQ _ _).symm
      _ = ecMul 1 Q := by rw [inv_mul_cancel₀ hdiff]
      _ = Q := ecMul_one Q
  exact ⟨extract P YB hordP hordYB (hv₁.1.trans hv₂.1.symm),
         extract R K hordR hordK (hv₁.2.trans hv₂.2.symm)⟩

/-- Third-party judge verification predicate for SDSS1 (uses public `P, YA, YB`,
    disputed `(c, h, s)`, Bob-disclosed `(R, K)`, and DLEQ certificate `∃ xB, ...`,
    requiring NO secret `xB` from the judge). -/
def judgeVerifySDSS1 (P YA YB R K : G) (kdf1 : G → ZMod r) (mac : G → ZMod r → ZMod r)
    (m c h s : ZMod r) : Prop :=
  sdss1ReconstructR P YA h s = R ∧
  (∃ xB : ZMod r, ecMul xB P = YB ∧ ecMul xB R = K) ∧
  otpDec c (kdf1 K) = m ∧
  mac K m = h

/-- Third-party judge verification predicate for SDSS2 (without `xB`). -/
def judgeVerifySDSS2 (P YA YB R K : G) (kdf1 : G → ZMod r) (mac : G → ZMod r → ZMod r)
    (m c h s : ZMod r) : Prop :=
  sdss2ReconstructR P YA h s = R ∧
  (∃ xB : ZMod r, ecMul xB P = YB ∧ ecMul xB R = K) ∧
  otpDec c (kdf1 K) = m ∧
  mac K m = h

/-- **Judge SDSS1 completeness**: every honest SDSS1 signcryptext passes third-party
    judge verification without revealing `xB` to the judge. -/
theorem judge_sdss1_complete (P : G) (hordP : r • P = 0)
    (kdf1 : G → ZMod r) (mac : G → ZMod r → ZMod r)
    (xA xB v m : ZMod r)
    (hden : mac (ecMul v (ecMul xB P)) m + xA ≠ 0) :
    let K := ecMul v (ecMul xB P)
    let R := ecMul v P
    let h := mac K m
    let c := otpEnc m (kdf1 K)
    let s := sdss1SignScalar v h xA
    judgeVerifySDSS1 P (ecMul xA P) (ecMul xB P) R K kdf1 mac m c h s := by
  dsimp only [judgeVerifySDSS1]
  refine ⟨sdss1_ephemeral_reconstruct P hordP xA v _ hden,
          ⟨xB, rfl, (cdh_bridge_eq P hordP v xB).1.symm⟩,
          otp_dec_enc m _, rfl⟩

/-- **Judge SDSS2 completeness**: every honest SDSS2 signcryptext passes third-party
    judge verification without revealing `xB` to the judge. -/
theorem judge_sdss2_complete (P : G) (hordP : r • P = 0)
    (kdf1 : G → ZMod r) (mac : G → ZMod r → ZMod r)
    (xA xB v m : ZMod r)
    (hden : 1 + xA * mac (ecMul v (ecMul xB P)) m ≠ 0) :
    let K := ecMul v (ecMul xB P)
    let R := ecMul v P
    let h := mac K m
    let c := otpEnc m (kdf1 K)
    let s := sdss2SignScalar v h xA
    judgeVerifySDSS2 P (ecMul xA P) (ecMul xB P) R K kdf1 mac m c h s := by
  dsimp only [judgeVerifySDSS2]
  refine ⟨sdss2_ephemeral_reconstruct P hordP xA v _ hden,
          ⟨xB, rfl, (cdh_bridge_eq P hordP v xB).1.symm⟩,
          otp_dec_enc m _, rfl⟩

/-- **Judge SDSS1 non-repudiation soundness**:
    any transcript accepted by the third-party judge satisfies Bob's exact SDSS1
    unsigncryption equation `sdss1UnsigncryptK P YA xB h s = K` for Bob's unique
    secret key `xB` (preventing receiver framing and sender repudiation). -/
theorem judge_sdss1_sound (P YA : G) (hordP : r • P = 0) (hP : P ≠ 0) (hordYA : r • YA = 0)
    (xB : ZMod r) (R K : G) (kdf1 : G → ZMod r) (mac : G → ZMod r → ZMod r)
    (m c h s : ZMod r)
    (hj : judgeVerifySDSS1 P YA (ecMul xB P) R K kdf1 mac m c h s) :
    sdss1UnsigncryptK P YA xB h s = K ∧ otpDec c (kdf1 K) = m ∧ mac K m = h := by
  rcases hj with ⟨hR, ⟨xB', hxB', hK⟩, hdec, hmac⟩
  have hxeq : xB' = xB := ecMul_injective P hordP hP hxB'
  subst hxeq
  refine ⟨?_, hdec, hmac⟩
  rw [sdss1_cdh_key_bridge P YA hordP hordYA xB' h s, hR, hK]

/-- **Judge SDSS2 non-repudiation soundness**:
    any transcript accepted by the third-party judge satisfies Bob's exact SDSS2
    unsigncryption equation `sdss2UnsigncryptK P YA xB h s = K` for Bob's unique
    secret key `xB`. -/
theorem judge_sdss2_sound (P YA : G) (hordP : r • P = 0) (hP : P ≠ 0) (hordYA : r • YA = 0)
    (xB : ZMod r) (R K : G) (kdf1 : G → ZMod r) (mac : G → ZMod r → ZMod r)
    (m c h s : ZMod r)
    (hj : judgeVerifySDSS2 P YA (ecMul xB P) R K kdf1 mac m c h s) :
    sdss2UnsigncryptK P YA xB h s = K ∧ otpDec c (kdf1 K) = m ∧ mac K m = h := by
  rcases hj with ⟨hR, ⟨xB', hxB', hK⟩, hdec, hmac⟩
  have hxeq : xB' = xB := ecMul_injective P hordP hP hxB'
  subst hxeq
  refine ⟨?_, hdec, hmac⟩
  rw [sdss2_cdh_key_bridge P YA hordP hordYA xB' h s, hR, hK]

end JudgeNonRepudiation

end ZhengSigncryption
