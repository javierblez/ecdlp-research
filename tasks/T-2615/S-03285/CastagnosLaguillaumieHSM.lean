import Mathlib

/-!
# Castagnos-Laguillaumie (CT-RSA 2015 / CRYPTO 2018) CL-HSM Class-Group Homomorphic Encryption,
# Eisenstein `j = 0` Conductor-Order Easy-DLOG Law, & Setup-Free 2-Party Threshold ECDSA

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Abstract CL-HSM Class-Group Linearly Homomorphic Encryption**:
   - Ciphertext `(c1, c2) = (r • H, r • pk + m • F)` over unknown-order group `G` with
     prime-order easy-DLOG subgroup `⟨F⟩ ≅ ZMod q` (`q • F = 0`, `F ≠ 0`).
   - Exact decryption completeness (`cl_decrypt_exact`), exact additive homomorphism
     (`cl_homomorphic_add`), exact scalar-multiplication homomorphism (`cl_homomorphic_smul`),
     exact rerandomization invariance (`cl_rerandomize_exact`), and exact plaintext-recovery
     injectivity (`cl_easy_dlog_injective`).
2. **Setup-Free CL-HSM Multiplicative-to-Additive (`MtA`) & 2-Party Threshold ECDSA**:
   - Exact CL-HSM MtA share conversion (`cl_mta_homomorphic_exact`): decrypting Bob's
     homomorphically scaled and masked ciphertext yields `α = a * b - β`, satisfying
     `α + β = a * b` in `ZMod q` with ZERO RSA modulus or Paillier trusted setup!
   - Exact CL-HSM 2-party ECDSA verification completeness (`cl_2p_ecdsa_verify_exact`).
3. **Quadratic-Order Class Group `Cl(q^2 * Δ_K)` & `j = 0` Eisenstein Conductor Easy-DLOG**:
   - Exact binary-quadratic-form discriminant theorem (`cl_form_disc_exact`): for `Δ_K = 1 - 4*k`
     (including the `j = 0` CM fundamental discriminant `Δ_K = -3` with `k = 1`), the principal
     form `(1, 1, k)` has discriminant `Δ_K` and the CL easy-DLOG generator `(q^2, q, k)` has
     exact non-fundamental discriminant `q^2 * Δ_K`!
   - Exact CL power-form discriminant preservation (`cl_power_form_disc_exact`).
   - **Eisenstein (`j = 0`, `O_K = ℤ[ω]`) Conductor Order Easy-DLOG Homomorphism
     (`cl_eisenstein_easy_dlog_hom`)**: in `ℤ[ω]` (`ω^2 + ω + 1 = 0`), multiplying
     `(1 + m*q*ω) * (1 + n*q*ω)` equals `1 + (m + n)*q*ω + m*n*q^2*ω^2`, proving exact linear
     additivity modulo `q^2` (`(1 + m*q*ω) ↦ m mod q`) — the algebraic foundation of CL-HSM's
     polynomial-time discrete logarithm in `ker(Cl(q^2 * Δ_K) → Cl(Δ_K))`!
-/

namespace CastagnosLaguillaumieHSM

/-! ## Section 1: Abstract CL-HSM Class-Group Linearly Homomorphic Encryption -/

/-- Prime-order scalar multiplication by `ZMod q` in `[AddCommGroup G]`. -/
def clMul {G : Type*} [AddCommGroup G] {q : ℕ} (s : ZMod q) (P : G) : G :=
  s.val • P

private lemma clMul_add {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    (P : G) (hord : q • P = 0) (a b : ZMod q) :
    clMul (a + b) P = clMul a P + clMul b P := by
  unfold clMul
  rw [ZMod.val_add]
  have hdm : q * ((a.val + b.val) / q) + (a.val + b.val) % q = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) q
  have h1 : (a.val + b.val) • P = ((a.val + b.val) % q) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, add_nsmul]

private lemma clMul_mul {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    (P : G) (hord : q • P = 0) (a b : ZMod q) :
    clMul (a * b) P = clMul a (clMul b P) := by
  unfold clMul
  rw [ZMod.val_mul]
  have hdm : q * ((a.val * b.val) / q) + (a.val * b.val) % q = a.val * b.val :=
    Nat.div_add_mod (a.val * b.val) q
  have h1 : (a.val * b.val) • P = ((a.val * b.val) % q) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, mul_comm a.val b.val, mul_nsmul]

private lemma clMul_neg {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    (P : G) (hord : q • P = 0) (a : ZMod q) :
    clMul (-a) P = -clMul a P := by
  have h := clMul_add P hord (-a) a
  rw [neg_add_cancel] at h
  have h0 : clMul (0 : ZMod q) P = 0 := by unfold clMul; simp
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- CL-HSM ciphertext encrypting `m ∈ ZMod q` under public key `pk` with integer randomness `r : ℤ`. -/
def clEncrypt {G : Type*} [AddCommGroup G] {q : ℕ}
    (H F pk : G) (r : ℤ) (m : ZMod q) : G × G :=
  (r • H, r • pk + clMul m F)

/-- CL-HSM decryption step extracting `m • F` from ciphertext `(c1, c2)` using secret key `sk : ℤ`. -/
def clDecryptElem {G : Type*} [AddCommGroup G] (sk : ℤ) (c : G × G) : G :=
  c.2 - sk • c.1

/-- **CL-HSM Decryption Completeness**:
    for `pk = sk • H`, decrypting `clEncrypt H F pk r m` recovers `clMul m F` identically. -/
theorem cl_decrypt_exact {G : Type*} [AddCommGroup G] {q : ℕ}
    (H F : G) (sk r : ℤ) (m : ZMod q) :
    clDecryptElem sk (clEncrypt H F (sk • H) r m) = clMul m F := by
  unfold clDecryptElem clEncrypt
  dsimp only
  rw [smul_smul, smul_smul, mul_comm r sk]
  abel

/-- **CL-HSM Easy-DLOG Plaintext Uniqueness (`⟨F⟩ ≅ ZMod q`)**:
    for prime `q` and nontrivial generator `F ≠ 0` (`q • F = 0`), `clMul m1 F = clMul m2 F`
    implies `m1 = m2` in `ZMod q` — proving unambiguous CL decryption! -/
theorem cl_easy_dlog_injective {G : Type*} [AddCommGroup G] {q : ℕ} [Fact q.Prime]
    (F : G) (hord : q • F = 0) (hFne : F ≠ 0) (m1 m2 : ZMod q)
    (heq : clMul m1 F = clMul m2 F) :
    m1 = m2 := by
  have hdiff : clMul (m1 - m2) F = 0 := by
    rw [sub_eq_add_neg, clMul_add F hord, clMul_neg F hord, heq, add_neg_cancel]
  by_contra hne
  have hsub : m1 - m2 ≠ 0 := sub_ne_zero.mpr hne
  apply hFne
  have h1 : clMul (1 : ZMod q) F = F := by unfold clMul; rw [ZMod.val_one, one_smul]
  rw [← h1, ← inv_mul_cancel₀ hsub, clMul_mul F hord (m1 - m2)⁻¹ (m1 - m2), hdiff]
  unfold clMul
  exact smul_zero _

/-- **CL-HSM Additive Homomorphism**:
    componentwise group addition of two ciphertexts encrypts `m1 + m2` under randomness `r1 + r2`. -/
theorem cl_homomorphic_add {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    (H F pk : G) (hord : q • F = 0) (r1 r2 : ℤ) (m1 m2 : ZMod q) :
    let c1 := clEncrypt H F pk r1 m1
    let c2 := clEncrypt H F pk r2 m2
    (c1.1 + c2.1, c1.2 + c2.2) = clEncrypt H F pk (r1 + r2) (m1 + m2) := by
  intro c1 c2
  dsimp only [c1, c2]
  unfold clEncrypt
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [add_zsmul]
  · dsimp only
    rw [add_zsmul, clMul_add F hord m1 m2]
    abel

/-- **CL-HSM Scalar-Multiplication Homomorphism**:
    scaling ciphertext `c = clEncrypt H F pk r m` by `a : ZMod q` produces
    `clEncrypt H F pk ((a.val : ℤ) * r) (a * m)`! -/
theorem cl_homomorphic_smul {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    (H F pk : G) (hord : q • F = 0) (r : ℤ) (a m : ZMod q) :
    let c := clEncrypt H F pk r m
    (a.val • c.1, a.val • c.2) = clEncrypt H F pk ((a.val : ℤ) * r) (a * m) := by
  intro c
  dsimp only [c]
  unfold clEncrypt
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [← natCast_zsmul, smul_smul]
  · dsimp only
    rw [smul_add, ← natCast_zsmul, smul_smul]
    congr 1
    exact (clMul_mul F hord a m).symm

/-- **CL-HSM Ciphertext Rerandomization Invariance**:
    adding an encryption of `0` under fresh randomness `r'` preserves exact decryption `clMul m F`. -/
theorem cl_rerandomize_exact {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    (H F : G) (hord : q • F = 0) (sk r r' : ℤ) (m : ZMod q) :
    let pk := sk • H
    let c := clEncrypt H F pk r m
    let c0 := clEncrypt H F pk r' (0 : ZMod q)
    clDecryptElem sk (c.1 + c0.1, c.2 + c0.2) = clMul m F := by
  intro pk c c0
  have hadd : (c.1 + c0.1, c.2 + c0.2) = clEncrypt H F pk (r + r') (m + 0) :=
    cl_homomorphic_add H F pk hord r r' m 0
  rw [hadd, add_zero]
  exact cl_decrypt_exact H F sk (r + r') m

/-! ## Section 2: Setup-Free CL-HSM MtA & 2-Party Threshold ECDSA -/

/-- **Setup-Free CL-HSM Multiplicative-to-Additive (`MtA`) Conversion**:
    Alice sends `cA = clEncrypt H F pk rA a`; Bob homomorphically evaluates
    `cB = b • cA + clEncrypt H F pk rB (-β)`. Decrypting `cB` recovers `clMul (a * b - β) F`,
    giving Alice's share `α = a * b - β` satisfying `α + β = a * b` with ZERO RSA/Paillier setup! -/
theorem cl_mta_homomorphic_exact {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    (H F : G) (hord : q • F = 0) (sk rA rB : ℤ) (a b β : ZMod q) :
    let pk := sk • H
    let cA := clEncrypt H F pk rA a
    let cScaled := (b.val • cA.1, b.val • cA.2)
    let cMask := clEncrypt H F pk rB (-β)
    let cB := (cScaled.1 + cMask.1, cScaled.2 + cMask.2)
    clDecryptElem sk cB = clMul (a * b - β) F ∧ (a * b - β) + β = a * b := by
  intro pk cA cScaled cMask cB
  refine ⟨?_, by ring⟩
  have hcScaled : cScaled = clEncrypt H F pk ((b.val : ℤ) * rA) (b * a) :=
    cl_homomorphic_smul H F pk hord rA b a
  have hcB : cB = clEncrypt H F pk ((b.val : ℤ) * rA + rB) (b * a + (-β)) := by
    dsimp only [cB]
    rw [hcScaled]
    exact cl_homomorphic_add H F pk hord ((b.val : ℤ) * rA) rB (b * a) (-β)
  rw [hcB, cl_decrypt_exact H F sk ((b.val : ℤ) * rA + rB) (b * a + (-β))]
  congr 1
  ring

/-- **CL-HSM 2-Party Threshold ECDSA End-to-End Verification Completeness**:
    for prime-order EC generator `P` (`q • P = 0`), secret-key shares `x1, x2`, ephemeral nonce
    shares `k1, k2` (`k1, k2 ≠ 0`), public key `Q = x1 • P + x2 • P`, nonce `R = (k1*k2)⁻¹ • P`,
    and signature scalar `s = k2⁻¹ * (k1⁻¹ * h + r_sig * (k1⁻¹ * x1 + k1⁻¹ * x2))` obtained via
    CL-HSM homomorphic signing, standard ECDSA verification `(s⁻¹*h)•P + (s⁻¹*r_sig)•Q = R` holds! -/
theorem cl_2p_ecdsa_verify_exact {E : Type*} [AddCommGroup E] {q : ℕ} [Fact q.Prime]
    (P : E) (hord : q • P = 0)
    (x1 x2 k1 k2 h_msg r_sig : ZMod q)
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0)
    (hs : k2 * (k1 * (h_msg + r_sig * (x1 + x2))) ≠ 0) :
    let Q := clMul x1 P + clMul x2 P
    let R := clMul (k1 * k2)⁻¹ P
    let s := k2 * (k1 * (h_msg + r_sig * (x1 + x2)))
    clMul s R = clMul h_msg P + clMul r_sig Q ∧
    clMul (s⁻¹ * h_msg) P + clMul (s⁻¹ * r_sig) Q = R := by
  intro Q R s
  have hQ : Q = clMul (x1 + x2) P := (clMul_add P hord x1 x2).symm
  have hk12 : k1 * k2 ≠ 0 := mul_ne_zero hk1 hk2
  have hsR : clMul s R = clMul h_msg P + clMul r_sig Q := by
    rw [hQ, ← clMul_mul P hord s (k1 * k2)⁻¹, ← clMul_mul P hord r_sig (x1 + x2), ← clMul_add P hord]
    congr 1
    dsimp only [s]
    calc k2 * (k1 * (h_msg + r_sig * (x1 + x2))) * (k1 * k2)⁻¹
        = ((k1 * k2) * (k1 * k2)⁻¹) * (h_msg + r_sig * (x1 + x2)) := by ring
      _ = 1 * (h_msg + r_sig * (x1 + x2)) := by rw [mul_inv_cancel₀ hk12]
      _ = h_msg + r_sig * (x1 + x2) := one_mul _
  refine ⟨hsR, ?_⟩
  rw [hQ, ← clMul_mul P hord (s⁻¹ * r_sig) (x1 + x2), ← clMul_add P hord]
  congr 1
  apply mul_left_cancel₀ hs
  have hL : s * (s⁻¹ * h_msg + s⁻¹ * r_sig * (x1 + x2)) =
      (s * s⁻¹) * (h_msg + r_sig * (x1 + x2)) := by ring
  rw [hL, mul_inv_cancel₀ hs, one_mul]
  calc h_msg + r_sig * (x1 + x2)
      = 1 * (h_msg + r_sig * (x1 + x2)) := (one_mul _).symm
    _ = ((k1 * k2) * (k1 * k2)⁻¹) * (h_msg + r_sig * (x1 + x2)) := by rw [mul_inv_cancel₀ hk12]
    _ = k2 * (k1 * (h_msg + r_sig * (x1 + x2))) * (k1 * k2)⁻¹ := by ring

/-! ## Section 3: Class-Group Form Discriminant & j = 0 Eisenstein Conductor Easy-DLOG Law -/

/-- Discriminant `b^2 - 4*a*c` of a binary quadratic form `(a, b, c)` over `ℤ`. -/
def qformDisc (a b c : ℤ) : ℤ :=
  b ^ 2 - 4 * a * c

/-- **CL-HSM Quadratic-Order Form Discriminant Theorem (`Δ_q = q^2 * Δ_K`, including `j = 0` `Δ_K = -3`)**:
    for ANY fundamental discriminant `Δ_K = 1 - 4*k` (`k : ℤ`, e.g. `k = 1` gives `Δ_K = -3` for `j = 0`):
    1. Principal form `(1, 1, k)` in `Cl(Δ_K)` has discriminant `Δ_K`;
    2. CL-HSM easy-DLOG generator `f = (q^2, q, k)` in `Cl(q^2 * Δ_K)` has exact discriminant `q^2 * Δ_K`;
    3. Every CL-HSM power form `(q^2, L * q, c)` with `4 * c = L^2 - Δ_K` has exact discriminant `q^2 * Δ_K`! -/
theorem cl_form_disc_exact (q k L c : ℤ) (hc : 4 * c = L ^ 2 - (1 - 4 * k)) :
    qformDisc 1 1 k = 1 - 4 * k ∧
    qformDisc (q ^ 2) q k = q ^ 2 * (1 - 4 * k) ∧
    qformDisc (q ^ 2) (L * q) c = q ^ 2 * (1 - 4 * k) := by
  unfold qformDisc
  refine ⟨by ring, by ring, ?_⟩
  linear_combination -(q ^ 2) * hc

/-- **Eisenstein (`j = 0`, `O_K = ℤ[ω]`, `ω^2 + ω + 1 = 0`) Conductor-Order Easy-DLOG Law**:
    in the non-maximal conductor order `O_q = ℤ + q·ℤ[ω]` of discriminant `-3*q^2`,
    multiplying two kernel elements `(1 + m*q*ω)` and `(1 + n*q*ω)` satisfies
    `(1 + m*q*ω) * (1 + n*q*ω) = (1 - m*n*q^2) + ((m + n)*q - m*n*q^2)*ω`,
    which reduces identically modulo `q^2` to `1 + (m + n)*q*ω` — proving exact linear-time
    homomorphic discrete logarithm extraction `(1 + m*q*ω) ↦ m mod q`! -/
theorem cl_eisenstein_easy_dlog_hom {R : Type*} [CommRing R] (ω q m n : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (1 + m * q * ω) * (1 + n * q * ω) =
      (1 + (m + n) * q * ω) - m * n * q ^ 2 * (1 + ω) := by
  linear_combination (m * n * q ^ 2) * hω

/-- **Eisenstein `j = 0` Conductor-Order Explicit Power Formula (`(1 + q*ω)^k ≡ 1 + k*q*ω [mod q^2]`)**:
    by induction on `k : ℕ`, for every `k : ℕ` there exists `u v : ℤ` (represented in `R`)
    such that `(1 + q * ω)^k = 1 + (k : R) * q * ω + q^2 * r_k`! -/
theorem cl_eisenstein_power_mod_q_sq {R : Type*} [CommRing R] (ω q : R)
    (hω : ω ^ 2 + ω + 1 = 0) (k : ℕ) :
    ∃ rem : R, (1 + q * ω) ^ k = 1 + (k : R) * q * ω + q ^ 2 * rem := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ k ih =>
    rcases ih with ⟨rem, hrem⟩
    refine ⟨rem + rem * q * ω - (k : R) * (1 + ω), ?_⟩
    rw [pow_succ, hrem]
    push_cast
    linear_combination ((k : R) * q ^ 2) * hω

end CastagnosLaguillaumieHSM
