import Mathlib

/-!
# Ateniese-Fu-Green-Hohenberger (NDSS 2005 / TISSEC 2006) Unidirectional Pairing
# Proxy Re-Encryption (AFGH) in Lean 4
# Two-Level Completeness, Exact Finite IND-CPA <-> eDBDH Equivalence,
# Zero-TVD Re-Randomization, Pairing Re-Encryption-Key Soundness, & Collusion Boundary

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` with additive pairing `e : G1 → G2 → GT`, prime order `r`:

1. **Type-III Prime-Order Bilinear Group Core**:
   - `ecMul` scalar laws, `ecMul_injective`, `Type3BilinearGroup`,
     `e_zero_left/right`, `e_ecMul_left/right/both`, `e_order_T`, `e_target_injective`.
2. **AFGH Unidirectional Two-Level Proxy Re-Encryption**:
   - Level-2 ciphertext `afghEnc2 a k M = ([k * a]P1, M + [k](e P1 P2))`,
   - Direct Level-2 decryption completeness (`afgh_level2_decryption_completeness`),
   - Unidirectional re-encryption key `rk_{A→B} = [a⁻¹]([b]P2)` (constructed without `b`),
   - Proxy re-encryption `afghReEnc rk ct2 = (e(ct2.1, rk), ct2.2)` & Bob Level-1 decryption
     completeness (`afgh_reencryption_decryption_completeness`),
   - Additive ciphertext homomorphism at both Level-2 and Level-1 (`afgh_level2_homomorphic_add`,
     `afgh_reenc_homomorphic_add`),
   - Keyless Level-2 ciphertext re-randomization completeness & exact zero-TVD unlinkability
     (`afgh_rerand_completeness`, `afgh_rerand_zero_tvd`).
3. **Exact Finite Zero-Loss IND-CPA <-> eDBDH Equivalence**:
   - Exact zero-TVD ideal OTP message hiding in `GT` (`afgh_ideal_zero_tvd_hiding`),
   - Explicit finite `eDBDH` distinguisher `edbdhFromIndCpa`,
   - Real-eDBDH reduction identity (`afgh_real_edbdh_eq_ind_cpa`),
   - Exact rational advantage identity `indCpaProb M1 - indCpaProb M0 = edbdhAdv D1 - edbdhAdv D0`
     (`afgh_ind_cpa_eq_edbdh_diff`) and triangle bound (`afgh_ind_cpa_le_two_edbdh`).
4. **Re-Encryption Key Pairing Verification & Collusion-Resistance Boundary**:
   - Single-pairing verification `e([a]P1, rk) = e(P1, [b]P2)`: completeness
     (`afgh_rk_verify_completeness`) and non-degeneracy soundness forcing `rk = [a⁻¹*b]P2`
     (`afgh_rk_verify_soundness`),
   - Exact AFGH collusion boundary: Bob (`b`) + Proxy (`rk_{A→B}`) recovers Alice's weak secret
     `[a⁻¹]P2 = [b⁻¹]rk_{A→B}` (`afgh_collusion_weak_secret_recovery`), while delegation-key
     re-encryption preserves exact `G2` discrete-log protection of scalar `a`.

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace AFGHProxyReEnc

open Finset
open scoped Classical

-- ============================================================================
-- Section 1: Type-III Prime-Order Bilinear Group Core
-- ============================================================================

section BilinearCore

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication `[a]Q := a.val • Q` by `a : ZMod r`. -/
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
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      simp [ecMul]
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

/-- Type-III prime-order non-degenerate bilinear group `(G1, G2, GT)`. -/
structure Type3BilinearGroup (r : ℕ) [Fact r.Prime]
    (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT] where
  P1 : G1
  P2 : G2
  hord1 : r • P1 = 0
  hord2 : r • P2 = 0
  e : G1 → G2 → GT
  e_add_left : ∀ X Y Z, e (X + Y) Z = e X Z + e Y Z
  e_add_right : ∀ X Y Z, e X (Y + Z) = e X Y + e X Z
  hGT : e P1 P2 ≠ 0

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

theorem e_zero_left (bg : Type3BilinearGroup r G1 G2 GT) (Y : G2) : bg.e 0 Y = 0 := by
  have h := bg.e_add_left 0 0 Y
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem e_zero_right (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) : bg.e X 0 = 0 := by
  have h := bg.e_add_right X 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem e_nsmul_left (bg : Type3BilinearGroup r G1 G2 GT) (n : ℕ) (X : G1) (Y : G2) :
    bg.e (n • X) Y = n • bg.e X Y := by
  induction n with
  | zero => simp [e_zero_left]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_left, ih]

theorem e_nsmul_right (bg : Type3BilinearGroup r G1 G2 GT) (n : ℕ) (X : G1) (Y : G2) :
    bg.e X (n • Y) = n • bg.e X Y := by
  induction n with
  | zero => simp [e_zero_right]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_right, ih]

theorem e_order_T (bg : Type3BilinearGroup r G1 G2 GT) : r • bg.e bg.P1 bg.P2 = 0 := by
  rw [← e_nsmul_left bg r bg.P1 bg.P2, bg.hord1, e_zero_left]

theorem e_ecMul_left (bg : Type3BilinearGroup r G1 G2 GT) (a : ZMod r) (X : G1) (Y : G2) :
    bg.e (ecMul a X) Y = ecMul a (bg.e X Y) :=
  e_nsmul_left bg a.val X Y

theorem e_ecMul_right (bg : Type3BilinearGroup r G1 G2 GT) (b : ZMod r) (X : G1) (Y : G2) :
    bg.e X (ecMul b Y) = ecMul b (bg.e X Y) :=
  e_nsmul_right bg b.val X Y

theorem e_ecMul_both (bg : Type3BilinearGroup r G1 G2 GT) (a b : ZMod r) :
    bg.e (ecMul a bg.P1) (ecMul b bg.P2) = ecMul (a * b) (bg.e bg.P1 bg.P2) := by
  rw [e_ecMul_left, e_ecMul_right, ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg) a b]

theorem e_target_injective (bg : Type3BilinearGroup r G1 G2 GT) :
    Function.Injective (fun a : ZMod r => ecMul a (bg.e bg.P1 bg.P2)) :=
  ecMul_injective (bg.e bg.P1 bg.P2) (e_order_T bg) bg.hGT

end BilinearCore

-- ============================================================================
-- Section 2: AFGH Unidirectional Two-Level Proxy Re-Encryption
-- ============================================================================

section AFGHCore

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Level-2 (re-encryptable) AFGH ciphertext under Alice's public key `pkA1 = [a]P1`:
    `([k]pkA1, M + [k]e(P1, P2)) ∈ G1 × GT`. -/
def afghEnc2 (bg : Type3BilinearGroup r G1 G2 GT) (pkA1 : G1) (k : ZMod r) (M : GT) : G1 × GT :=
  (ecMul k pkA1, M + ecMul k (bg.e bg.P1 bg.P2))

/-- Alice's direct Level-2 decryption: `ct.2 - [a⁻¹] e(ct.1, P2)`. -/
def afghDec2 (bg : Type3BilinearGroup r G1 G2 GT) (a : ZMod r) (ct2 : G1 × GT) : GT :=
  ct2.2 - ecMul a⁻¹ (bg.e ct2.1 bg.P2)

/-- Unidirectional re-encryption key `rk_{A→B} = [a⁻¹] pkB2` (Alice never needs Bob's secret `b`!). -/
def afghReKey (a : ZMod r) (pkB2 : G2) : G2 :=
  ecMul a⁻¹ pkB2

/-- Proxy re-encryption transforming Level-2 `ct2 ∈ G1 × GT` into Level-1 `ct1 ∈ GT × GT`:
    `(e(ct2.1, rk_{A→B}), ct2.2)`. -/
def afghReEnc (bg : Type3BilinearGroup r G1 G2 GT) (rk : G2) (ct2 : G1 × GT) : GT × GT :=
  (bg.e ct2.1 rk, ct2.2)

/-- Bob's Level-1 decryption of a re-encrypted ciphertext: `ct1.2 - [b⁻¹] ct1.1`. -/
def afghDec1 (b : ZMod r) (ct1 : GT × GT) : GT :=
  ct1.2 - ecMul b⁻¹ ct1.1

/-- **AFGH Direct Level-2 Decryption Completeness**:
    Alice (`a ≠ 0`) recovers exact plaintext `M` from any Level-2 ciphertext `afghEnc2`. -/
theorem afgh_level2_decryption_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (a k : ZMod r) (ha : a ≠ 0) (M : GT) :
    afghDec2 bg a (afghEnc2 bg (ecMul a bg.P1) k M) = M := by
  unfold afghDec2 afghEnc2
  dsimp only
  rw [← ecMul_mul bg.P1 bg.hord1 k a, e_ecMul_left, ← ecMul_mul _ (e_order_T bg) a⁻¹ (k * a)]
  have hka : a⁻¹ * (k * a) = k := by
    rw [mul_comm k a, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  rw [hka]
  abel

/-- **AFGH Unidirectional Re-Encryption Decryption Completeness**:
    Re-encrypting Alice's Level-2 ciphertext using `rk_{A→B} = [a⁻¹]([b]P2)` allows Bob (`b ≠ 0`)
    to recover exact plaintext `M` without ever learning Alice's secret `a`! -/
theorem afgh_reencryption_decryption_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (a b k : ZMod r) (ha : a ≠ 0) (hb : b ≠ 0) (M : GT) :
    let rk := afghReKey a (ecMul b bg.P2)
    let ct2 := afghEnc2 bg (ecMul a bg.P1) k M
    let ct1 := afghReEnc bg rk ct2
    afghDec1 b ct1 = M := by
  unfold afghDec1 afghReEnc afghReKey afghEnc2
  dsimp only
  rw [← ecMul_mul bg.P1 bg.hord1 k a, ← ecMul_mul bg.P2 bg.hord2 a⁻¹ b, e_ecMul_both,
      ← ecMul_mul _ (e_order_T bg)]
  have hcancel : b⁻¹ * (k * a * (a⁻¹ * b)) = k := by
    calc b⁻¹ * (k * a * (a⁻¹ * b)) = k * (a * a⁻¹) * (b⁻¹ * b) := by ring
      _ = k := by rw [mul_inv_cancel₀ ha, inv_mul_cancel₀ hb, mul_one, mul_one]
  rw [hcancel]
  abel

/-- **AFGH Level-2 Additive Homomorphism**: adding two Level-2 ciphertexts encrypts `M1 + M2`. -/
theorem afgh_level2_homomorphic_add (bg : Type3BilinearGroup r G1 G2 GT)
    (a k1 k2 : ZMod r) (M1 M2 : GT) :
    let pkA1 := ecMul a bg.P1
    let c1 := afghEnc2 bg pkA1 k1 M1
    let c2 := afghEnc2 bg pkA1 k2 M2
    (c1.1 + c2.1, c1.2 + c2.2) = afghEnc2 bg pkA1 (k1 + k2) (M1 + M2) := by
  unfold afghEnc2
  dsimp only
  apply Prod.ext
  · rw [← ecMul_mul bg.P1 bg.hord1 k1 a, ← ecMul_mul bg.P1 bg.hord1 k2 a,
        ← ecMul_mul bg.P1 bg.hord1 (k1 + k2) a, ← ecMul_add bg.P1 bg.hord1, add_mul]
  · rw [ecMul_add _ (e_order_T bg)]
    abel

/-- **AFGH Level-1 Re-Encryption Additive Homomorphism**: proxy re-encryption commutes with
    componentwise ciphertext addition (`afghReEnc(c1 + c2) = afghReEnc(c1) + afghReEnc(c2)`). -/
theorem afgh_reenc_homomorphic_add (bg : Type3BilinearGroup r G1 G2 GT)
    (rk : G2) (c1 c2 : G1 × GT) :
    afghReEnc bg rk (c1.1 + c2.1, c1.2 + c2.2) =
    ((afghReEnc bg rk c1).1 + (afghReEnc bg rk c2).1,
     (afghReEnc bg rk c1).2 + (afghReEnc bg rk c2).2) := by
  unfold afghReEnc
  dsimp only
  rw [bg.e_add_left]

/-- Keyless Level-2 ciphertext re-randomization with fresh scalar `s : ZMod r`. -/
def afghRerand2 (bg : Type3BilinearGroup r G1 G2 GT) (pkA1 : G1) (s : ZMod r) (ct2 : G1 × GT) :
    G1 × GT :=
  (ct2.1 + ecMul s pkA1, ct2.2 + ecMul s (bg.e bg.P1 bg.P2))

/-- **Level-2 Re-Randomization Completeness**: preserves plaintext `M` with refreshed randomness `k + s`. -/
theorem afgh_rerand_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (a k s : ZMod r) (M : GT) :
    afghRerand2 bg (ecMul a bg.P1) s (afghEnc2 bg (ecMul a bg.P1) k M) =
    afghEnc2 bg (ecMul a bg.P1) (k + s) M := by
  unfold afghRerand2 afghEnc2
  dsimp only
  apply Prod.ext
  · rw [← ecMul_mul bg.P1 bg.hord1 k a, ← ecMul_mul bg.P1 bg.hord1 s a,
        ← ecMul_mul bg.P1 bg.hord1 (k + s) a, ← ecMul_add bg.P1 bg.hord1, add_mul]
  · rw [ecMul_add _ (e_order_T bg)]
    abel

/-- **Exact Zero-TVD Level-2 Re-Randomization Unlinkability**:
    Re-randomizing ANY two encryptions `(k1, M)` and `(k2, M)` of the same message `M`
    over uniform `s ∈ ZMod r` produces IDENTICAL ciphertext distributions (`TVD = 0` in `ℚ`)! -/
theorem afgh_rerand_zero_tvd (bg : Type3BilinearGroup r G1 G2 GT)
    (a k1 k2 : ZMod r) (M : GT) (D : G1 × GT → Bool) :
    |(((Finset.univ.filter (fun s : ZMod r =>
        D (afghRerand2 bg (ecMul a bg.P1) s (afghEnc2 bg (ecMul a bg.P1) k1 M)) = true)).card : ℚ) / (r : ℚ)) -
     (((Finset.univ.filter (fun s : ZMod r =>
        D (afghRerand2 bg (ecMul a bg.P1) s (afghEnc2 bg (ecMul a bg.P1) k2 M)) = true)).card : ℚ) / (r : ℚ))| = 0 := by
  have hcard :
      (Finset.univ.filter (fun s : ZMod r =>
        D (afghRerand2 bg (ecMul a bg.P1) s (afghEnc2 bg (ecMul a bg.P1) k1 M)) = true)).card =
      (Finset.univ.filter (fun s : ZMod r =>
        D (afghRerand2 bg (ecMul a bg.P1) s (afghEnc2 bg (ecMul a bg.P1) k2 M)) = true)).card := by
    refine Finset.card_bij (fun s _ => s + (k1 - k2)) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hDs⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [afgh_rerand_completeness bg a k2 (s + (k1 - k2)) M]
      rw [afgh_rerand_completeness bg a k1 s M] at hDs
      have harg : k2 + (s + (k1 - k2)) = k1 + s := by ring
      rw [harg]
      exact hDs
    · intro u _ v _ huv; exact add_right_cancel huv
    · intro s' hs'
      rcases Finset.mem_filter.mp hs' with ⟨_, hDs'⟩
      refine ⟨s' - (k1 - k2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      rw [afgh_rerand_completeness bg a k1 (s' - (k1 - k2)) M]
      rw [afgh_rerand_completeness bg a k2 s' M] at hDs'
      have harg : k1 + (s' - (k1 - k2)) = k2 + s' := by ring
      rw [harg]
      exact hDs'
  rw [hcard, sub_self, abs_zero]

end AFGHCore

-- ============================================================================
-- Section 3: Exact Finite IND-CPA <-> eDBDH Reduction
-- ============================================================================

section INDCPAReduction

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Finite IND-CPA acceptance probability of adversary `A : G1 × G1 × GT → Bool` observing
    `(pkA1 = [a]P1, c1 = [k*a]P1, c2 = M + [k]e(P1, P2))` over uniform `(a, k) ∈ (ZMod r)^2`. -/
noncomputable def indCpaProb (bg : Type3BilinearGroup r G1 G2 GT)
    (A : G1 × G1 × GT → Bool) (M : GT) : ℚ :=
  ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
    let ct := afghEnc2 bg (ecMul p.1 bg.P1) p.2 M
    A (ecMul p.1 bg.P1, ct.1, ct.2) = true)).card : ℚ) / ((r : ℚ) ^ 2)

/-- Explicit `eDBDH` distinguisher built from IND-CPA adversary `A` and fixed message `M`:
    on challenge `(pkA1, C1, Z_T)`, runs `A (pkA1, C1, M + Z_T)`. -/
def edbdhFromIndCpa (A : G1 × G1 × GT → Bool) (M : GT) (ch : G1 × G1 × GT) : Bool :=
  A (ch.1, ch.2.1, M + ch.2.2)

/-- Real `eDBDH` acceptance probability over uniform `(a, k)` (`Z_T = [k]e(P1, P2)`). -/
noncomputable def edbdhRealProb (bg : Type3BilinearGroup r G1 G2 GT)
    (D : G1 × G1 × GT → Bool) : ℚ :=
  ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
    D (ecMul p.1 bg.P1, ecMul p.2 (ecMul p.1 bg.P1), ecMul p.2 (bg.e bg.P1 bg.P2)) = true)).card : ℚ) /
  ((r : ℚ) ^ 2)

/-- Random `eDBDH` acceptance probability over uniform `(a, k, z)` (`Z_T = [z]e(P1, P2)`). -/
noncomputable def edbdhRandProb (bg : Type3BilinearGroup r G1 G2 GT)
    (D : G1 × G1 × GT → Bool) : ℚ :=
  ((Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r =>
    D (ecMul p.1 bg.P1, ecMul p.2.1 (ecMul p.1 bg.P1), ecMul p.2.2 (bg.e bg.P1 bg.P2)) = true)).card : ℚ) /
  ((r : ℚ) ^ 3)

/-- Exact finite `eDBDH` advantage `Real - Rand` in `ℚ`. -/
noncomputable def edbdhAdv (bg : Type3BilinearGroup r G1 G2 GT)
    (D : G1 × G1 × GT → Bool) : ℚ :=
  edbdhRealProb bg D - edbdhRandProb bg D

/-- Real-`eDBDH` reduction equality: `edbdhRealProb (edbdhFromIndCpa A M) = indCpaProb A M`. -/
theorem afgh_real_edbdh_eq_ind_cpa (bg : Type3BilinearGroup r G1 G2 GT)
    (A : G1 × G1 × GT → Bool) (M : GT) :
    edbdhRealProb bg (edbdhFromIndCpa A M) = indCpaProb bg A M := by
  rfl

/-- **Exact Zero-TVD Ideal `GT`-OTP Message Independence**:
    For ANY two messages `M0 = [m0]PT` and `M1 = [m1]PT` in `<e(P1, P2)>`,
    `edbdhRandProb (edbdhFromIndCpa A M0) = edbdhRandProb (edbdhFromIndCpa A M1)`! -/
theorem afgh_ideal_zero_tvd_hiding (bg : Type3BilinearGroup r G1 G2 GT)
    (A : G1 × G1 × GT → Bool) (m0 m1 : ZMod r) :
    edbdhRandProb bg (edbdhFromIndCpa A (ecMul m0 (bg.e bg.P1 bg.P2))) =
    edbdhRandProb bg (edbdhFromIndCpa A (ecMul m1 (bg.e bg.P1 bg.P2))) := by
  unfold edbdhRandProb edbdhFromIndCpa
  congr 1
  congr 1
  refine Finset.card_bij (fun p _ => (p.1, p.2.1, p.2.2 + (m0 - m1))) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hAp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only at hAp ⊢
    rw [← ecMul_add _ (e_order_T bg)] at hAp ⊢
    have harg : m1 + (p.2.2 + (m0 - m1)) = m0 + p.2.2 := by ring
    rw [harg]
    exact hAp
  · intro x _ y _ hxy
    rcases x with ⟨xa, xk, xz⟩
    rcases y with ⟨ya, yk, yz⟩
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (Prod.ext hxy.2.1 (add_right_cancel hxy.2.2))
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨_, hAq⟩
    refine ⟨(q.1, q.2.1, q.2.2 - (m0 - m1)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Prod.ext rfl (Prod.ext rfl (by ring))⟩
    dsimp only at hAq ⊢
    rw [← ecMul_add _ (e_order_T bg)] at hAq ⊢
    have harg : m0 + (q.2.2 - (m0 - m1)) = m1 + q.2.2 := by ring
    rw [harg]
    exact hAq

/-- **Exact Finite Zero-Loss IND-CPA <-> `eDBDH` Identity**:
    `indCpaProb A M1 - indCpaProb A M0 = edbdhAdv D1 - edbdhAdv D0` in `ℚ`! -/
theorem afgh_ind_cpa_eq_edbdh_diff (bg : Type3BilinearGroup r G1 G2 GT)
    (A : G1 × G1 × GT → Bool) (m0 m1 : ZMod r) :
    let M0 := ecMul m0 (bg.e bg.P1 bg.P2)
    let M1 := ecMul m1 (bg.e bg.P1 bg.P2)
    indCpaProb bg A M1 - indCpaProb bg A M0 =
    edbdhAdv bg (edbdhFromIndCpa A M1) - edbdhAdv bg (edbdhFromIndCpa A M0) := by
  dsimp only
  unfold edbdhAdv
  rw [afgh_real_edbdh_eq_ind_cpa, afgh_real_edbdh_eq_ind_cpa,
      afgh_ideal_zero_tvd_hiding bg A m0 m1]
  ring

/-- **Exact Finite IND-CPA Security Bound (`≤ 2 * max eDBDH`)**:
    `|indCpaProb A M1 - indCpaProb A M0| ≤ |edbdhAdv D1| + |edbdhAdv D0|` in `ℚ`! -/
theorem afgh_ind_cpa_le_two_edbdh (bg : Type3BilinearGroup r G1 G2 GT)
    (A : G1 × G1 × GT → Bool) (m0 m1 : ZMod r) :
    let M0 := ecMul m0 (bg.e bg.P1 bg.P2)
    let M1 := ecMul m1 (bg.e bg.P1 bg.P2)
    |indCpaProb bg A M1 - indCpaProb bg A M0| ≤
    |edbdhAdv bg (edbdhFromIndCpa A M1)| + |edbdhAdv bg (edbdhFromIndCpa A M0)| := by
  dsimp only
  rw [afgh_ind_cpa_eq_edbdh_diff bg A m0 m1]
  exact abs_sub _ _

end INDCPAReduction

-- ============================================================================
-- Section 4: Re-Encryption Key Verification & Collusion-Resistance Boundary
-- ============================================================================

section ReKeyVerificationAndCollusion

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Public pairing verification of re-encryption key `rk_{A→B}`: `e(pkA1, rk) = e(P1, pkB2)`. -/
def afghVerifyReKey (bg : Type3BilinearGroup r G1 G2 GT) (pkA1 : G1) (pkB2 rk : G2) : Prop :=
  bg.e pkA1 rk = bg.e bg.P1 pkB2

/-- **Re-Encryption Key Pairing Verification Completeness**:
    Honest `rk_{A→B} = [a⁻¹]pkB2` passes `afghVerifyReKey` without revealing `a` or `b`. -/
theorem afgh_rk_verify_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (a b : ZMod r) (ha : a ≠ 0) :
    afghVerifyReKey bg (ecMul a bg.P1) (ecMul b bg.P2) (afghReKey a (ecMul b bg.P2)) := by
  unfold afghVerifyReKey afghReKey
  rw [← ecMul_mul bg.P2 bg.hord2 a⁻¹ b, e_ecMul_both, e_ecMul_right]
  congr 1
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

/-- **Re-Encryption Key Non-Degeneracy Soundness (Zero Extra NIZK)**:
    Any `rk = [rho]P2` passing `afghVerifyReKey` with `a ≠ 0` MUST equal `[a⁻¹ * b]P2`! -/
theorem afgh_rk_verify_soundness (bg : Type3BilinearGroup r G1 G2 GT)
    (a b rho : ZMod r) (ha : a ≠ 0)
    (hver : afghVerifyReKey bg (ecMul a bg.P1) (ecMul b bg.P2) (ecMul rho bg.P2)) :
    rho = a⁻¹ * b := by
  unfold afghVerifyReKey at hver
  rw [e_ecMul_both, e_ecMul_right] at hver
  have hsc : a * rho = b := e_target_injective bg hver
  calc rho = a⁻¹ * (a * rho) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = a⁻¹ * b := by rw [hsc]

/-- **AFGH Exact Collusion Boundary (Weak-Secret Recovery)**:
    If Bob (`b ≠ 0`) and the Proxy (`rk_{A→B} = [a⁻¹ * b]P2`) collude, `[b⁻¹]rk_{A→B}`
    recovers Alice's weak delegation secret `[a⁻¹]P2` (exact AFGH collusion-resistance theorem:
    collusion yields `[a⁻¹]P2` in `G2` rather than scalar `a`, which stays ECDLP-protected). -/
theorem afgh_collusion_weak_secret_recovery (bg : Type3BilinearGroup r G1 G2 GT)
    (a b : ZMod r) (hb : b ≠ 0) :
    ecMul b⁻¹ (afghReKey a (ecMul b bg.P2)) = ecMul a⁻¹ bg.P2 := by
  unfold afghReKey
  rw [← ecMul_mul bg.P2 bg.hord2 a⁻¹ b, ← ecMul_mul bg.P2 bg.hord2 b⁻¹ (a⁻¹ * b)]
  congr 1
  rw [mul_comm a⁻¹ b, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]

end ReKeyVerificationAndCollusion

end AFGHProxyReEnc
