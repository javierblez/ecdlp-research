import Mathlib

/-!
# ElGamal Public-Key Encryption, Exact Finite IND-CPA <-> DDH Equivalence,
# Verifiable Re-Encryption Mixnet Shuffles, & Threshold Lagrange Decryption

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` satisfying `r • P = 0` and `P ≠ 0` (prime `r`):

1. **Prime-Order Group Core**: `ZMod r` scalar multiplication `ecMul`, algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), injectivity (`ecMul_injective`), and prime-order
   linear inversion (`ecMul_solve_of_ord`).
2. **ElGamal Encryption, Homomorphism & Re-Encryption**:
   - Exact decryption completeness (`elgamal_correctness`),
   - Additive ciphertext homomorphism (`elgamal_homomorphic_add`) & scalar homomorphism
     (`elgamal_homomorphic_scalar`),
   - Re-encryption plaintext preservation (`elgamal_reenc_correctness`) and exact zero-TVD
     re-randomization (`elgamal_reenc_perfect_rerandomization`).
3. **Exact Finite IND-CPA <-> DDH Reduction Identity**:
   - Explicit reduction distinguisher `ddhFromIndCpa`,
   - Real-DDH reduction equality (`elgamal_real_ddh_eq_ind_cpa`),
   - Exact message-independence of the Random-DDH oracle (`elgamal_random_ddh_message_independent`),
   - Exact zero-loss rational identity `indCpaProb M1 - indCpaProb M0 = ddhAdv D1 - ddhAdv D0`
     (`elgamal_ind_cpa_eq_ddh_diff`) and triangle bound (`elgamal_ind_cpa_ddh_bound`).
4. **Verifiable Re-Encryption Mixnet Shuffle & Chaum-Pedersen DLEQ Proof**:
   - Plaintext multiset preservation under arbitrary permutation + re-encryption
     (`mixnet_shuffle_plaintext_invariant`),
   - Aggregate Bayer-Groth / Neff product homomorphism (`mixnet_shuffle_product_homomorphism`),
   - Exact zero-TVD multi-ciphertext shuffle unlinkability (`mixnet_shuffle_perfect_unlinkability`),
   - Chaum-Pedersen DLEQ completeness (`reenc_dleq_completeness`) and two-transcript special
     soundness proving zero plaintext tampering (`reenc_dleq_special_soundness`).
5. **`(t, n)` Threshold ElGamal Lagrange Partial Decryption**:
   - Exact Shamir / Lagrange reconstruction at `0` (`lagrange_eval_zero_sum`),
   - Threshold ElGamal partial-decryption correctness (`threshold_elgamal_lagrange_decryption`),
   - Partial-decryption Chaum-Pedersen DLEQ soundness (`threshold_partial_dleq_soundness`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace ElGamalMixnet

open Finset Polynomial

-- ============================================================================
-- Section 1: Prime-Order Elliptic-Curve Group Core
-- ============================================================================

section GroupCore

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

theorem ecMul_sum {ι : Type*} (s : Finset ι) (Q : G) (hord : r • Q = 0) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  induction s using Finset.cons_induction with
  | empty => simp [ecMul_zero]
  | cons a s _ha ih => rw [Finset.sum_cons, Finset.sum_cons, ecMul_add Q hord, ih]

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

omit [Fact r.Prime] in
theorem ecMul_ord_of_ord (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  simp only [ecMul]
  rw [← mul_nsmul, mul_comm, mul_nsmul, hord, nsmul_zero]

theorem ecMul_solve_of_ord (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c d : ZMod r) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c P) :
    ecMul (c * d⁻¹) P = Q := by
  have h1 : ecMul d⁻¹ (ecMul d Q) = ecMul d⁻¹ (ecMul c P) := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul P hordP, mul_comm d⁻¹ c] at h1
  exact h1.symm

end GroupCore

-- ============================================================================
-- Section 2: ElGamal Encryption, Homomorphism & Zero-TVD Re-Encryption
-- ============================================================================

section ElGamalCore

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Additive-notation elliptic-curve ElGamal ciphertext `(C₁, C₂) ∈ G × G`. -/
structure ElGamalCT (G : Type*) where
  c1 : G
  c2 : G
  deriving DecidableEq

/-- ElGamal encryption of group message `M` under public key `pk` with nonce `k : ZMod r`. -/
def elgamalEnc (P pk M : G) (k : ZMod r) : ElGamalCT G :=
  ⟨ecMul k P, M + ecMul k pk⟩

/-- ElGamal decryption under secret key `sk : ZMod r`: `C₂ - [sk]C₁`. -/
def elgamalDec (sk : ZMod r) (ct : ElGamalCT G) : G :=
  ct.c2 - ecMul sk ct.c1

/-- ElGamal re-encryption of ciphertext `ct` under public key `pk` with blinding `s : ZMod r`. -/
def elgamalReEnc (P pk : G) (ct : ElGamalCT G) (s : ZMod r) : ElGamalCT G :=
  ⟨ct.c1 + ecMul s P, ct.c2 + ecMul s pk⟩

/-- **Exact ElGamal Decryption Completeness**: for EVERY `sk, k : ZMod r` and `M : G`,
    decrypting `elgamalEnc P ([sk]P) M k` with `sk` recovers `M` identically. -/
theorem elgamal_correctness (P M : G) (hordP : r • P = 0) (sk k : ZMod r) :
    elgamalDec sk (elgamalEnc P (ecMul sk P) M k) = M := by
  unfold elgamalDec elgamalEnc
  dsimp only
  rw [← ecMul_mul P hordP, ← ecMul_mul P hordP, mul_comm k sk, add_sub_cancel_right]

/-- **ElGamal Additive Ciphertext Homomorphism**: componentwise addition of encryptions of
    `M₁` (nonce `k₁`) and `M₂` (nonce `k₂`) equals an encryption of `M₁ + M₂` (nonce `k₁ + k₂`). -/
theorem elgamal_homomorphic_add (P pk M₁ M₂ : G) (hordP : r • P = 0) (hordPk : r • pk = 0)
    (k₁ k₂ : ZMod r) :
    let ct₁ := elgamalEnc P pk M₁ k₁
    let ct₂ := elgamalEnc P pk M₂ k₂
    (⟨ct₁.c1 + ct₂.c1, ct₁.c2 + ct₂.c2⟩ : ElGamalCT G) =
      elgamalEnc P pk (M₁ + M₂) (k₁ + k₂) := by
  unfold elgamalEnc
  dsimp only
  congr 1
  · exact (ecMul_add P hordP k₁ k₂).symm
  · rw [ecMul_add pk hordPk k₁ k₂]; abel

/-- **ElGamal Scalar Ciphertext Homomorphism**: scaling a ciphertext by `a : ZMod r` scales
    both the encrypted plaintext and the encryption nonce by `a`. -/
theorem elgamal_homomorphic_scalar (P pk M : G)
    (hordP : r • P = 0) (hordPk : r • pk = 0) (a k : ZMod r) :
    let ct := elgamalEnc P pk M k
    (⟨ecMul a ct.c1, ecMul a ct.c2⟩ : ElGamalCT G) =
      elgamalEnc P pk (ecMul a M) (a * k) := by
  unfold elgamalEnc
  dsimp only
  congr 1
  · exact (ecMul_mul P hordP a k).symm
  · calc ecMul a (M + ecMul k pk) = ecMul a M + ecMul a (ecMul k pk) := by
          simp only [ecMul, smul_add]
      _ = ecMul a M + ecMul (a * k) pk := by rw [← ecMul_mul pk hordPk a k]

/-- **ElGamal Re-Encryption Plaintext Invariance**: re-encrypting ANY ciphertext `ct` with ANY
    blinding `s : ZMod r` preserves `elgamalDec sk` identically! -/
theorem elgamal_reenc_correctness (P : G) (hordP : r • P = 0) (sk s : ZMod r)
    (ct : ElGamalCT G) :
    elgamalDec sk (elgamalReEnc P (ecMul sk P) ct s) = elgamalDec sk ct := by
  unfold elgamalDec elgamalReEnc
  dsimp only
  have hdist : ecMul sk (ct.c1 + ecMul s P) = ecMul sk ct.c1 + ecMul sk (ecMul s P) := by
    simp only [ecMul, smul_add]
  rw [hdist, ← ecMul_mul P hordP, ← ecMul_mul P hordP, mul_comm s sk]
  abel

/-- **Exact Zero-TVD Re-Encryption Rerandomization**: for any valid ciphertext `ct = Enc(M, k₀)`
    and ANY target ciphertext `ct'`, re-encrypting `ct` with uniform `s ∈ ZMod r` assigns the
    EXACT same count to `ct'` as fresh encryption `Enc(M, k)` over uniform `k ∈ ZMod r`. -/
theorem elgamal_reenc_perfect_rerandomization [DecidableEq G]
    (P pk M : G) (hordP : r • P = 0) (hordPk : r • pk = 0)
    (k₀ : ZMod r) (ct' : ElGamalCT G) :
    (Finset.univ.filter (fun s : ZMod r =>
      elgamalReEnc P pk (elgamalEnc P pk M k₀) s = ct')).card =
    (Finset.univ.filter (fun k : ZMod r =>
      elgamalEnc P pk M k = ct')).card := by
  have hpt : ∀ s : ZMod r,
      elgamalReEnc P pk (elgamalEnc P pk M k₀) s = elgamalEnc P pk M (k₀ + s) := by
    intro s
    unfold elgamalReEnc elgamalEnc
    dsimp only
    congr 1
    · exact (ecMul_add P hordP k₀ s).symm
    · rw [ecMul_add pk hordPk k₀ s]; abel
  refine Finset.card_bij (fun s _ => k₀ + s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [← hpt s]; exact hs
  · intro s₁ _ s₂ _ heq
    exact add_left_cancel heq
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨k - k₀, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpt (k - k₀), add_sub_cancel]
    exact hk

end ElGamalCore

-- ============================================================================
-- Section 3: Exact Finite IND-CPA <-> DDH Reduction Identity
-- ============================================================================

section IndCpaDdhEquivalence

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Real DDH acceptance count of distinguisher `D` on `([k]P, [a]P, [a*k]P)` over `(ZMod r)^2`. -/
def ddhRealCount (P : G) (D : G × G × G → Bool) : ℕ :=
  (Finset.univ.filter (fun ak : ZMod r × ZMod r =>
    D (ecMul ak.2 P, ecMul ak.1 P, ecMul (ak.1 * ak.2) P) = true)).card

/-- Random DDH acceptance count of distinguisher `D` on `([k]P, [a]P, [z]P)` over `(ZMod r)^3`. -/
def ddhRandCount (P : G) (D : G × G × G → Bool) : ℕ :=
  (Finset.univ.filter (fun akz : ZMod r × ZMod r × ZMod r =>
    D (ecMul akz.2.1 P, ecMul akz.1 P, ecMul akz.2.2 P) = true)).card

/-- Exact finite DDH distinguishing advantage of `D` in `ℚ`. -/
def ddhAdv (P : G) (D : G × G × G → Bool) : ℚ :=
  (ddhRealCount (r := r) P D : ℚ) / ((r : ℚ) ^ 2) -
  (ddhRandCount (r := r) P D : ℚ) / ((r : ℚ) ^ 3)

/-- Exact finite IND-CPA acceptance probability of adversary `A` on challenge plaintext `M`. -/
def indCpaProb (P M : G) (A : G → ElGamalCT G → Bool) : ℚ :=
  ((Finset.univ.filter (fun ak : ZMod r × ZMod r =>
    A (ecMul ak.1 P) (elgamalEnc P (ecMul ak.1 P) M ak.2) = true)).card : ℚ) / ((r : ℚ) ^ 2)

/-- Explicit zero-overhead DDH reduction distinguisher built from IND-CPA adversary `A` and
    message `M`: feeds public key `Y` and ciphertext `(X, M + Z)` into `A`. -/
def ddhFromIndCpa (A : G → ElGamalCT G → Bool) (M : G) (triple : G × G × G) : Bool :=
  A triple.2.1 ⟨triple.1, M + triple.2.2⟩

/-- Real DDH tuples feed `A` the exact honest ElGamal encryption distribution for `M`. -/
theorem elgamal_real_ddh_eq_ind_cpa (P M : G) (hordP : r • P = 0)
    (A : G → ElGamalCT G → Bool) :
    (ddhRealCount (r := r) P (ddhFromIndCpa A M) : ℚ) / ((r : ℚ) ^ 2) =
    indCpaProb (r := r) P M A := by
  unfold ddhRealCount indCpaProb ddhFromIndCpa elgamalEnc
  congr 2
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro ak _
  dsimp only
  rw [← ecMul_mul P hordP, mul_comm ak.2 ak.1]

/-- **Exact Message Independence in the Random-DDH World**:
    Over uniform `(a, k, z) ∈ (ZMod r)^3`, the random mask `[z]P` acts as an exact one-time pad
    on the prime-order subgroup `⟨P⟩`, so `ddhRandCount P (ddhFromIndCpa A ([m₀]P))` equals
    `ddhRandCount P (ddhFromIndCpa A ([m₁]P))` identically for ALL `m₀, m₁ : ZMod r`! -/
theorem elgamal_random_ddh_message_independent (P : G) (hordP : r • P = 0)
    (A : G → ElGamalCT G → Bool) (m₀ m₁ : ZMod r) :
    ddhRandCount (r := r) P (ddhFromIndCpa A (ecMul m₀ P)) =
    ddhRandCount (r := r) P (ddhFromIndCpa A (ecMul m₁ P)) := by
  unfold ddhRandCount ddhFromIndCpa
  let φ : ZMod r × ZMod r × ZMod r → ZMod r × ZMod r × ZMod r :=
    fun akz => (akz.1, akz.2.1, akz.2.2 + (m₀ - m₁))
  refine Finset.card_bij (fun akz _ => φ akz) ?_ ?_ ?_
  · intro akz hakz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hakz ⊢
    dsimp only [φ]
    have hmask : ecMul m₁ P + ecMul (akz.2.2 + (m₀ - m₁)) P = ecMul m₀ P + ecMul akz.2.2 P := by
      rw [← ecMul_add P hordP, ← ecMul_add P hordP]
      congr 1; ring
    rw [hmask]
    exact hakz
  · intro x _ y _ heq
    dsimp only [φ] at heq
    rcases x with ⟨xa, xk, xz⟩
    rcases y with ⟨ya, yk, yz⟩
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨heq.1, heq.2.1, add_right_cancel heq.2.2⟩
  · intro akz hakz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hakz
    refine ⟨(akz.1, akz.2.1, akz.2.2 - (m₀ - m₁)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmask : ecMul m₀ P + ecMul (akz.2.2 - (m₀ - m₁)) P = ecMul m₁ P + ecMul akz.2.2 P := by
        rw [← ecMul_add P hordP, ← ecMul_add P hordP]
        congr 1; ring
      rw [hmask]
      exact hakz
    · dsimp only [φ]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ring

/-- **Exact Finite ElGamal IND-CPA <-> DDH Identity**:
    For ANY IND-CPA adversary `A` and ANY two subgroup plaintexts `M₀ = [m₀]P`, `M₁ = [m₁]P`,
    `indCpaProb P M₁ A - indCpaProb P M₀ A = ddhAdv P D₁ - ddhAdv P D₀` identically in `ℚ`! -/
theorem elgamal_ind_cpa_eq_ddh_diff (P : G) (hordP : r • P = 0)
    (A : G → ElGamalCT G → Bool) (m₀ m₁ : ZMod r) :
    indCpaProb (r := r) P (ecMul m₁ P) A - indCpaProb (r := r) P (ecMul m₀ P) A =
      ddhAdv (r := r) P (ddhFromIndCpa A (ecMul m₁ P)) -
      ddhAdv (r := r) P (ddhFromIndCpa A (ecMul m₀ P)) := by
  unfold ddhAdv
  rw [elgamal_real_ddh_eq_ind_cpa P (ecMul m₁ P) hordP A,
      elgamal_real_ddh_eq_ind_cpa P (ecMul m₀ P) hordP A,
      elgamal_random_ddh_message_independent P hordP A m₀ m₁]
  ring

/-- **Exact Finite ElGamal IND-CPA Security Bound**:
    `|Pr[A(Enc(M₁)) = 1] - Pr[A(Enc(M₀)) = 1]| ≤ |Adv_DDH(D₁)| + |Adv_DDH(D₀)|`. -/
theorem elgamal_ind_cpa_ddh_bound (P : G) (hordP : r • P = 0)
    (A : G → ElGamalCT G → Bool) (m₀ m₁ : ZMod r) :
    |indCpaProb (r := r) P (ecMul m₁ P) A - indCpaProb (r := r) P (ecMul m₀ P) A| ≤
      |ddhAdv (r := r) P (ddhFromIndCpa A (ecMul m₁ P))| +
      |ddhAdv (r := r) P (ddhFromIndCpa A (ecMul m₀ P))| := by
  rw [elgamal_ind_cpa_eq_ddh_diff P hordP A m₀ m₁]
  exact abs_sub _ _

end IndCpaDdhEquivalence

-- ============================================================================
-- Section 4: Verifiable Re-Encryption Mixnet Shuffle & Chaum-Pedersen DLEQ
-- ============================================================================

section MixnetShuffleAndDLEQ

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Mixnet re-encryption shuffle applying permutation `π : Equiv.Perm (Fin n)` and independent
    re-encryption blindings `s : Fin n → ZMod r` to an input vector `cts : Fin n → ElGamalCT G`. -/
def mixnetShuffle {n : ℕ} (P pk : G) (cts : Fin n → ElGamalCT G)
    (π : Equiv.Perm (Fin n)) (s : Fin n → ZMod r) (i : Fin n) : ElGamalCT G :=
  elgamalReEnc P pk (cts (π i)) (s i)

/-- **Mixnet Plaintext Preservation**: every output slot `i` decrypts to the exact plaintext
    of input slot `π i`. -/
theorem mixnet_shuffle_plaintext_invariant {n : ℕ} (P : G) (hordP : r • P = 0)
    (sk : ZMod r) (cts : Fin n → ElGamalCT G)
    (π : Equiv.Perm (Fin n)) (s : Fin n → ZMod r) (i : Fin n) :
    elgamalDec sk (mixnetShuffle P (ecMul sk P) cts π s i) = elgamalDec sk (cts (π i)) :=
  elgamal_reenc_correctness P hordP sk (s i) (cts (π i))

/-- **Aggregate Mixnet Product Homomorphism (Bayer-Groth / Neff Aggregate Check)**:
    The componentwise sum of all `n` shuffled ciphertexts equals the re-encryption of the
    componentwise sum of all `n` input ciphertexts under aggregate randomness `∑ i, s i`. -/
theorem mixnet_shuffle_product_homomorphism {n : ℕ} (P pk : G)
    (hordP : r • P = 0) (hordPk : r • pk = 0)
    (cts : Fin n → ElGamalCT G) (π : Equiv.Perm (Fin n)) (s : Fin n → ZMod r) :
    let out := mixnetShuffle P pk cts π s
    (⟨∑ i : Fin n, (out i).c1, ∑ i : Fin n, (out i).c2⟩ : ElGamalCT G) =
      elgamalReEnc P pk ⟨∑ i : Fin n, (cts i).c1, ∑ i : Fin n, (cts i).c2⟩ (∑ i : Fin n, s i) := by
  unfold mixnetShuffle elgamalReEnc
  dsimp only
  congr 1
  · rw [Finset.sum_add_distrib, Equiv.sum_comp π (fun i => (cts i).c1), ecMul_sum Finset.univ P hordP s]
  · rw [Finset.sum_add_distrib, Equiv.sum_comp π (fun i => (cts i).c2), ecMul_sum Finset.univ pk hordPk s]

/-- **Exact Zero-TVD Joint Mixnet Shuffle Unlinkability**:
    Given input ciphertexts `cts i = Enc(M_i, k₀_i)` and ANY permutation `π : Equiv.Perm (Fin n)`,
    for ANY distinguisher `D : (Fin n → ElGamalCT G) → Bool`, the joint distribution of the entire
    shuffled output vector over uniform `s : Fin n → ZMod r` has EXACT statistical distance `0`
    from fresh encryptions of `M ∘ π` (completely erasing original nonces `k₀`). -/
theorem mixnet_shuffle_perfect_unlinkability {n : ℕ} (P pk : G)
    (hordP : r • P = 0) (hordPk : r • pk = 0)
    (M : Fin n → G) (k₀ : Fin n → ZMod r) (π : Equiv.Perm (Fin n))
    (D : (Fin n → ElGamalCT G) → Bool) :
    |(((Finset.univ.filter (fun s : Fin n → ZMod r =>
        D (mixnetShuffle P pk (fun i => elgamalEnc P pk (M i) (k₀ i)) π s) = true)).card : ℚ) /
        (Fintype.card (Fin n → ZMod r) : ℚ)) -
     (((Finset.univ.filter (fun k : Fin n → ZMod r =>
        D (fun i => elgamalEnc P pk (M (π i)) (k i)) = true)).card : ℚ) /
        (Fintype.card (Fin n → ZMod r) : ℚ))| = 0 := by
  have hpt : ∀ s : Fin n → ZMod r,
      mixnetShuffle P pk (fun i => elgamalEnc P pk (M i) (k₀ i)) π s =
        fun i => elgamalEnc P pk (M (π i)) (k₀ (π i) + s i) := by
    intro s
    funext i
    unfold mixnetShuffle elgamalReEnc elgamalEnc
    dsimp only
    congr 1
    · exact (ecMul_add P hordP (k₀ (π i)) (s i)).symm
    · rw [ecMul_add pk hordPk (k₀ (π i)) (s i)]; abel
  let φ : (Fin n → ZMod r) ≃ (Fin n → ZMod r) :=
    { toFun := fun s i => k₀ (π i) + s i
      invFun := fun k i => k i - k₀ (π i)
      left_inv := fun s => by funext i; ring
      right_inv := fun k => by funext i; ring }
  have hcard :
      (Finset.univ.filter (fun s : Fin n → ZMod r =>
        D (mixnetShuffle P pk (fun i => elgamalEnc P pk (M i) (k₀ i)) π s) = true)).card =
      (Finset.univ.filter (fun k : Fin n → ZMod r =>
        D (fun i => elgamalEnc P pk (M (π i)) (k i)) = true)).card := by
    refine Finset.card_bij (fun s _ => φ s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [hpt s] at hs
      exact hs
    · intro s₁ _ s₂ _ heq; exact φ.injective heq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨φ.symm k, ?_, φ.apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpt (φ.symm k)]
      have harg : ∀ i : Fin n, k₀ (π i) + φ.symm k i = k i :=
        fun i => congrFun (φ.apply_symm_apply k) i
      simp only [harg]
      exact hk
  rw [hcard, sub_self, abs_zero]

/-- Chaum-Pedersen DLEQ verification equation for `(P, H; U, V)` proving `∃ s, U = [s]P ∧ V = [s]H`. -/
def dleqVerify (P H U V R₁ R₂ : G) (c z : ZMod r) : Prop :=
  ecMul z P = R₁ + ecMul c U ∧ ecMul z H = R₂ + ecMul c V

/-- **Chaum-Pedersen Re-Encryption Proof Completeness**: an honest re-encryption `ct' = ReEnc(ct, s)`
    with nonce `w` and response `z = w + c * s` passes `dleqVerify` on `(P, pk; ct'.c1 - ct.c1, ct'.c2 - ct.c2)`. -/
theorem reenc_dleq_completeness (P pk : G) (hordP : r • P = 0) (hordPk : r • pk = 0)
    (ct : ElGamalCT G) (s w c : ZMod r) :
    let ct' := elgamalReEnc P pk ct s
    dleqVerify P pk (ct'.c1 - ct.c1) (ct'.c2 - ct.c2)
      (ecMul w P) (ecMul w pk) c (w + c * s) := by
  unfold dleqVerify elgamalReEnc
  dsimp only
  rw [add_sub_cancel_left, add_sub_cancel_left]
  exact ⟨by rw [ecMul_add P hordP, ← ecMul_mul P hordP],
         by rw [ecMul_add pk hordPk, ← ecMul_mul pk hordPk]⟩

/-- **Chaum-Pedersen Re-Encryption Two-Transcript Special Soundness (Zero Plaintext Tampering)**:
    Two accepting DLEQ transcripts `(c₁, z₁)` and `(c₂, z₂)` (`c₁ ≠ c₂`) on `(P, pk; Δ₁, Δ₂)`
    extract `s* = (z₁ - z₂) * (c₁ - c₂)⁻¹` satisfying `ct'.c1 - ct.c1 = [s*]P` and
    `ct'.c2 - ct.c2 = [s*]pk`, which forces `elgamalDec sk ct' = elgamalDec sk ct`! -/
theorem reenc_dleq_special_soundness (P : G) (hordP : r • P = 0) (sk : ZMod r)
    (ct ct' : ElGamalCT G) (hordD1 : r • (ct'.c1 - ct.c1) = 0) (hordD2 : r • (ct'.c2 - ct.c2) = 0)
    (R₁ R₂ : G) (c₁ z₁ c₂ z₂ : ZMod r) (hne : c₁ ≠ c₂)
    (hv₁ : dleqVerify P (ecMul sk P) (ct'.c1 - ct.c1) (ct'.c2 - ct.c2) R₁ R₂ c₁ z₁)
    (hv₂ : dleqVerify P (ecMul sk P) (ct'.c1 - ct.c1) (ct'.c2 - ct.c2) R₁ R₂ c₂ z₂) :
    let sStar : ZMod r := (z₁ - z₂) * (c₁ - c₂)⁻¹
    ct'.c1 - ct.c1 = ecMul sStar P ∧
    ct'.c2 - ct.c2 = ecMul sStar (ecMul sk P) ∧
    elgamalDec sk ct' = elgamalDec sk ct := by
  intro sStar
  have hordPk : r • ecMul sk P = 0 := ecMul_ord_of_ord P hordP sk
  have hrel1 : ecMul (c₁ - c₂) (ct'.c1 - ct.c1) = ecMul (z₁ - z₂) P := by
    rw [ecMul_sub _ hordD1, ecMul_sub P hordP, hv₁.1, hv₂.1]; abel
  have hrel2 : ecMul (c₁ - c₂) (ct'.c2 - ct.c2) = ecMul (z₁ - z₂) (ecMul sk P) := by
    rw [ecMul_sub _ hordD2, ecMul_sub _ hordPk, hv₁.2, hv₂.2]; abel
  have hs1 : ecMul sStar P = ct'.c1 - ct.c1 :=
    ecMul_solve_of_ord P (ct'.c1 - ct.c1) hordP hordD1 (z₁ - z₂) (c₁ - c₂) (sub_ne_zero.mpr hne) hrel1
  have hs2 : ecMul sStar (ecMul sk P) = ct'.c2 - ct.c2 :=
    ecMul_solve_of_ord (ecMul sk P) (ct'.c2 - ct.c2) hordPk hordD2 (z₁ - z₂) (c₁ - c₂) (sub_ne_zero.mpr hne) hrel2
  refine ⟨hs1.symm, hs2.symm, ?_⟩
  have hct' : ct' = elgamalReEnc P (ecMul sk P) ct sStar := by
    unfold elgamalReEnc
    cases ct'
    dsimp only at hs1 hs2 ⊢
    congr 1
    · exact eq_add_of_sub_eq' hs1.symm
    · exact eq_add_of_sub_eq' hs2.symm
  rw [hct']
  exact elgamal_reenc_correctness P hordP sk sStar ct

end MixnetShuffleAndDLEQ

-- ============================================================================
-- Section 5: (t, n) Threshold ElGamal Lagrange Partial Decryption
-- ============================================================================

section ThresholdElGamal

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Explicit Lagrange basis polynomial `L_{S,i}(X) = ∏_{j ∈ S.erase i} (X - C j) * C (i - j)⁻¹`. -/
noncomputable def lagrangeBasis (S : Finset (ZMod r)) (i : ZMod r) : Polynomial (ZMod r) :=
  ∏ j ∈ S.erase i, (X - C j) * C ((i - j)⁻¹)

/-- Explicit public Lagrange coefficient at `x = 0` for shareholder `i ∈ S`:
    `λ_i = ∏_{j ∈ S \ {i}} (-j) * (i - j)⁻¹`. -/
def lagrangeCoeff (S : Finset (ZMod r)) (i : ZMod r) : ZMod r :=
  ∏ j ∈ S.erase i, (-j) * (i - j)⁻¹

private theorem eval_finset_sum_zmod {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∑ i ∈ T, g i).eval x = ∑ i ∈ T, (g i).eval x := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih => rw [Finset.sum_cons, eval_add, ih, Finset.sum_cons]

private theorem eval_finset_prod_zmod {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∏ i ∈ T, g i).eval x = ∏ i ∈ T, (g i).eval x := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih => rw [Finset.prod_cons, eval_mul, ih, Finset.prod_cons]

private theorem natDegree_sum_le_of_le {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (d : ℕ) (h : ∀ i ∈ T, (g i).natDegree ≤ d) :
    (∑ i ∈ T, g i).natDegree ≤ d := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih =>
    rw [Finset.sum_cons]
    exact le_trans (natDegree_add_le _ _)
      (max_le (h a (Finset.mem_cons_self a T))
        (ih (fun i hi => h i (Finset.mem_cons_of_mem hi))))

private theorem natDegree_prod_le_card {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (h : ∀ i ∈ T, (g i).natDegree ≤ 1) :
    (∏ i ∈ T, g i).natDegree ≤ T.card := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    have h1 := h a (Finset.mem_cons_self a T)
    have h2 := ih (fun i hi => h i (Finset.mem_cons_of_mem hi))
    have hmul : (g a * ∏ i ∈ T, g i).natDegree ≤ (g a).natDegree + (∏ i ∈ T, g i).natDegree :=
      natDegree_mul_le
    omega

/-- **Shamir / Lagrange Secret Reconstruction at `0`**:
    For ANY polynomial `f : (ZMod r)[X]` and ANY threshold coalition `S : Finset (ZMod r)`
    with `f.natDegree < S.card`, `∑ i ∈ S, f.eval i * lagrangeCoeff S i = f.eval 0`! -/
theorem lagrange_eval_zero_sum (S : Finset (ZMod r)) (f : Polynomial (ZMod r))
    (hdeg : f.natDegree < S.card) :
    ∑ i ∈ S, f.eval i * lagrangeCoeff S i = f.eval 0 := by
  let Q : Polynomial (ZMod r) := ∑ i ∈ S, C (f.eval i) * lagrangeBasis S i
  let P : Polynomial (ZMod r) := Q - f
  have hbasis_deg : ∀ i ∈ S, (C (f.eval i) * lagrangeBasis S i).natDegree ≤ S.card - 1 := by
    intro i hi
    have hfac : ∀ j ∈ S.erase i, ((X - C j) * C ((i - j)⁻¹)).natDegree ≤ 1 := by
      intro j _
      calc ((X - C j) * C ((i - j)⁻¹)).natDegree
          ≤ (X - C j).natDegree + (C ((i - j)⁻¹)).natDegree := natDegree_mul_le
        _ = 1 + 0 := by rw [natDegree_X_sub_C, natDegree_C]
        _ = 1 := rfl
    have hL : (lagrangeBasis S i).natDegree ≤ (S.erase i).card :=
      natDegree_prod_le_card (S.erase i) _ hfac
    rw [Finset.card_erase_of_mem hi] at hL
    calc (C (f.eval i) * lagrangeBasis S i).natDegree
        ≤ (C (f.eval i)).natDegree + (lagrangeBasis S i).natDegree := natDegree_mul_le
      _ ≤ 0 + (S.card - 1) := by rw [natDegree_C]; exact Nat.add_le_add_left hL 0
      _ = S.card - 1 := Nat.zero_add _
  have hQdeg : Q.natDegree ≤ S.card - 1 :=
    natDegree_sum_le_of_le S _ (S.card - 1) hbasis_deg
  have hPdeg : P.natDegree ≤ S.card - 1 :=
    le_trans (natDegree_sub_le Q f) (max_le hQdeg (by omega))
  have hPeval : ∀ k ∈ S, P.eval k = 0 := by
    intro k hk
    dsimp only [P, Q]
    rw [eval_sub, eval_finset_sum_zmod]
    have hsum : (∑ i ∈ S, (C (f.eval i) * lagrangeBasis S i).eval k) = f.eval k := by
      rw [Finset.sum_eq_single k]
      · simp only [eval_mul, eval_C, lagrangeBasis, eval_finset_prod_zmod, eval_sub, eval_X]
        have h1 : (∏ j ∈ S.erase k, (k - j) * (k - j)⁻¹) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          have hne : k - j ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm
          exact mul_inv_cancel₀ hne
        rw [h1, mul_one]
      · intro i _hi hne
        simp only [eval_mul, eval_C, lagrangeBasis, eval_finset_prod_zmod, eval_sub, eval_X]
        have hmem : k ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, hk⟩
        have h0 : (∏ j ∈ S.erase i, (k - j) * (i - j)⁻¹) = 0 :=
          Finset.prod_eq_zero hmem (by simp)
        rw [h0, mul_zero]
      · intro hnot; exact absurd hk hnot
    rw [hsum, sub_self]
  have hPzero : P = 0 := by
    by_contra hne
    have hsub : S ⊆ P.roots.toFinset := by
      intro k hk
      rw [Multiset.mem_toFinset, mem_roots hne]
      exact hPeval k hk
    have hcard : S.card ≤ P.natDegree :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le P.roots) (Polynomial.card_roots' P))
    omega
  have hQf : Q = f := sub_eq_zero.mp hPzero
  have hev := congrArg (fun p : Polynomial (ZMod r) => p.eval 0) hQf
  dsimp only [Q] at hev
  rw [eval_finset_sum_zmod] at hev
  rw [← hev]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_mul, eval_C, lagrangeBasis, lagrangeCoeff, eval_finset_prod_zmod, eval_sub,
    eval_X, zero_sub]

/-- **`(t, n)` Threshold ElGamal Lagrange Partial Decryption Completeness**:
    Given a Shamir secret-sharing polynomial `f` (`sk = f.eval 0`, `pk = [sk]P`) and ANY
    coalition `S` of size `|S| > f.natDegree`, combining partial decryptions `D_i = [f(i)]C₁`
    with public Lagrange coefficients `λ_i` recovers `[sk]C₁` and decrypts `ct = Enc(pk, M, k)`
    to exact plaintext `M` without ever reconstructing `sk`! -/
theorem threshold_elgamal_lagrange_decryption (P M : G) (hordP : r • P = 0)
    (S : Finset (ZMod r)) (f : Polynomial (ZMod r))
    (hdeg : f.natDegree < S.card) (k : ZMod r) :
    let ct := elgamalEnc P (ecMul (f.eval 0) P) M k
    let partialDec : ZMod r → G := fun i => ecMul (f.eval i) ct.c1
    (∑ i ∈ S, ecMul (lagrangeCoeff S i) (partialDec i) = ecMul (f.eval 0) ct.c1) ∧
    (ct.c2 - ∑ i ∈ S, ecMul (lagrangeCoeff S i) (partialDec i) = M) := by
  intro ct partialDec
  have hordC1 : r • ct.c1 = 0 := ecMul_ord_of_ord P hordP k
  have hcomb : ∑ i ∈ S, ecMul (lagrangeCoeff S i) (partialDec i) = ecMul (f.eval 0) ct.c1 := by
    have hterm : ∀ i ∈ S, ecMul (lagrangeCoeff S i) (partialDec i) =
        ecMul (f.eval i * lagrangeCoeff S i) ct.c1 := by
      intro i _
      dsimp only [partialDec]
      rw [← ecMul_mul ct.c1 hordC1, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← ecMul_sum S ct.c1 hordC1,
        lagrange_eval_zero_sum S f hdeg]
  refine ⟨hcomb, ?_⟩
  rw [hcomb]
  exact elgamal_correctness P M hordP (f.eval 0) k

/-- **Threshold Partial-Decryption Chaum-Pedersen DLEQ Soundness**:
    Two accepting DLEQ transcripts `(c₁, z₁)` and `(c₂, z₂)` (`c₁ ≠ c₂`) for shareholder `i`'s
    verification key `PK_i` and partial decryption `D_i` on `C₁` extract `sk_i*` satisfying
    BOTH `PK_i = [sk_i*]P` AND `D_i = [sk_i*]C₁` (preventing malformed partial shares)! -/
theorem threshold_partial_dleq_soundness (P C₁ PK_i D_i R₁ R₂ : G)
    (hordP : r • P = 0) (hordC1 : r • C₁ = 0)
    (hordPK : r • PK_i = 0) (hordD : r • D_i = 0)
    (c₁ z₁ c₂ z₂ : ZMod r) (hne : c₁ ≠ c₂)
    (hv₁ : dleqVerify P C₁ PK_i D_i R₁ R₂ c₁ z₁)
    (hv₂ : dleqVerify P C₁ PK_i D_i R₁ R₂ c₂ z₂) :
    let sk_i : ZMod r := (z₁ - z₂) * (c₁ - c₂)⁻¹
    ecMul sk_i P = PK_i ∧ ecMul sk_i C₁ = D_i := by
  intro sk_i
  have hrel1 : ecMul (c₁ - c₂) PK_i = ecMul (z₁ - z₂) P := by
    rw [ecMul_sub PK_i hordPK, ecMul_sub P hordP, hv₁.1, hv₂.1]; abel
  have hrel2 : ecMul (c₁ - c₂) D_i = ecMul (z₁ - z₂) C₁ := by
    rw [ecMul_sub D_i hordD, ecMul_sub C₁ hordC1, hv₁.2, hv₂.2]; abel
  exact ⟨ecMul_solve_of_ord P PK_i hordP hordPK (z₁ - z₂) (c₁ - c₂) (sub_ne_zero.mpr hne) hrel1,
         ecMul_solve_of_ord C₁ D_i hordC1 hordD (z₁ - z₂) (c₁ - c₂) (sub_ne_zero.mpr hne) hrel2⟩

end ThresholdElGamal

end ElGamalMixnet
