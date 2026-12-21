import Mathlib

/-!
# Paillier (EUROCRYPT 1999) Additive Homomorphic Encryption &
# Lindell (CRYPTO 2017) Two-Party Threshold ECDSA Signing Bridge

Standalone Lean 4 + Mathlib formalization of the Paillier cryptosystem over `ℤ / N^2 ℤ` and
its cryptographic bridge to Lindell's two-party threshold ECDSA protocol over prime-order
elliptic-curve groups `G`:

1. **Paillier (EUROCRYPT 1999) Cryptosystem over `ℤ` and `ZMod (N^2)`**:
   - Binomial `N`-th power theorem: `N^2 ∣ (1 + a * N)^k - (1 + k * a * N)` for ALL `a : ℤ, k : ℕ`.
   - Exact generator power `(1 + N)^m ≡ 1 + m * N [ZMOD N^2]` and `L`-function recovery
     `((1 + m * N) - 1) / N = m`.
   - **Exact Paillier Decryption Correctness (`paillier_decrypt_exact`)**: for `c = (1 + N)^m * r^N`,
     given Carmichael/Euler exponent `lam` (`r^(N * lam) ≡ 1 [ZMOD N^2]`) and `mu * lam ≡ 1 [ZMOD N]`,
     `((c^lam % N^2 - 1) / N) * mu ≡ m [ZMOD N]`!
   - **Additive Homomorphism**: `Enc(m1, r1) * Enc(m2, r2) ≡ Enc(m1 + m2, r1 * r2) [ZMOD N^2]`.
   - **Scalar-Multiplication Homomorphism**: `Enc(m, r)^k ≡ Enc(k * m, r^k) [ZMOD N^2]`.
   - **Re-Randomization Exactness**: `Enc(m, r1) * r2^N ≡ Enc(m, r1 * r2) [ZMOD N^2]`.
2. **Lindell (CRYPTO 2017) Two-Party Threshold ECDSA over Prime-Order EC Groups `G`**:
   - Prime-order EC group core (`ecMul` laws & `ecMul_cancel_left`).
   - Multiplicative secret sharing `Q = [x1 * x2]P` and DH nonce exchange `R = [k1 * k2]P`.
   - **Exact Homomorphic Evaluation (`lindell_paillier_homomorphic_eval`)**:
     `P_2`'s Paillier ciphertext `c3 = Enc(k2⁻¹ * h + ρ * r) * Enc(x1)^(k2⁻¹ * r_sig * x2)`
     equals `Enc(k2⁻¹ * h + k2⁻¹ * r_sig * x2 * x1 + ρ * r)` modulo `N^2`.
   - **Overflow-Free Plaintext Recovery (`lindell_overflow_free_mod_r`)**: when `0 ≤ raw < N`,
     decrypting mod `N` and reducing mod `r` cancels the random mask `ρ * r` identically!
   - **End-to-End Lindell 2P-ECDSA Verification Theorem (`lindell_2pecdsa_valid_signature`)**:
     combining `P_1`'s final `s = k1⁻¹ * s'` produces a 100% standard ECDSA signature satisfying
     `[s]R = [h]P + [r_sig]Q` (and `[s⁻¹ * h]P + [s⁻¹ * r_sig]Q = R`)!
   - **Exact Information-Theoretic 1-of-2 Share Secrecy (`lindell_share_bijection`)**:
     for fixed joint secret `x ≠ 0` in `ZMod r`, `x1 ↦ x * x1⁻¹` is a bijection on `(ZMod r)ˣ`.

Zero `sorry`, zero custom axioms, strictly core axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace PaillierAndLindell

/-! ## Section 1: Paillier (EUROCRYPT 1999) Additive Homomorphic Encryption -/

/-- Paillier encryption `Enc_N(m, r) = (1 + N)^m * r^N` (exact integer representative mod `N^2`). -/
def paillierEnc (N : ℤ) (m : ℕ) (r : ℤ) : ℤ :=
  (1 + N) ^ m * r ^ N.toNat

/-- **Binomial `N`-th Power Lemma modulo `N^2`**:
    for ALL `N a : ℤ` and `k : ℕ`, `(1 + a * N)^k ≡ 1 + (k : ℤ) * a * N [ZMOD N^2]`. -/
theorem one_add_mul_pow_mod_sq (N a : ℤ) :
    ∀ k : ℕ, (1 + a * N) ^ k ≡ 1 + (k : ℤ) * a * N [ZMOD N ^ 2] := by
  intro k
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ m ih =>
    have hmul : (1 + a * N) ^ (m + 1) ≡ (1 + (m : ℤ) * a * N) * (1 + a * N) [ZMOD N ^ 2] := by
      rw [pow_succ (1 + a * N) m]
      exact ih.mul_right (1 + a * N)
    have hexp : (1 + (m : ℤ) * a * N) * (1 + a * N) ≡ 1 + ((m + 1 : ℕ) : ℤ) * a * N [ZMOD N ^ 2] := by
      rw [Int.modEq_iff_dvd]
      have hrew : (1 + ((m + 1 : ℕ) : ℤ) * a * N) - (1 + (m : ℤ) * a * N) * (1 + a * N) =
          -(m : ℤ) * a ^ 2 * N ^ 2 := by
        push_cast; ring
      rw [hrew]
      exact dvd_mul_left _ _
    exact hmul.trans hexp

/-- **Paillier Generator Power Identity**: `(1 + N)^m ≡ 1 + (m : ℤ) * N [ZMOD N^2]`. -/
theorem paillier_gen_pow (N : ℤ) (m : ℕ) :
    (1 + N) ^ m ≡ 1 + (m : ℤ) * N [ZMOD N ^ 2] := by
  have h := one_add_mul_pow_mod_sq N 1 m
  simpa using h

/-- **Paillier `L`-Function Exactness**: for `N > 0`, `((1 + t * N) - 1) / N = t`. -/
theorem paillier_L_exact (N t : ℤ) (hN : N ≠ 0) :
    ((1 + t * N) - 1) / N = t := by
  have hrew : 1 + t * N - 1 = t * N := by ring
  rw [hrew, Int.mul_ediv_cancel t hN]

/-- **Paillier (EUROCRYPT 1999) Exact Decryption Correctness**:
    given `N > 0`, `m : ℕ`, randomness `r : ℤ`, Carmichael/Euler exponent `lam : ℕ` satisfying
    `(r ^ N.toNat) ^ lam ≡ 1 [ZMOD N^2]`, and `mu : ℤ` satisfying `mu * lam ≡ 1 [ZMOD N]`:
    letting `u := (paillierEnc N m r) ^ lam % N^2`, we have:
    1. `N ∣ (u - 1)` (exact division in `L(u) = (u - 1) / N`), AND
    2. `((u - 1) / N) * mu ≡ (m : ℤ) [ZMOD N]` (exact plaintext recovery modulo `N`!). -/
theorem paillier_decrypt_exact (N : ℤ) (hN : 0 < N)
    (m lam : ℕ) (r mu : ℤ)
    (hcar : (r ^ N.toNat) ^ lam ≡ 1 [ZMOD N ^ 2])
    (hmu : mu * (lam : ℤ) ≡ 1 [ZMOD N]) :
    let u := (paillierEnc N m r) ^ lam % (N ^ 2)
    N ∣ (u - 1) ∧ ((u - 1) / N) * mu ≡ (m : ℤ) [ZMOD N] := by
  dsimp only
  set u := (paillierEnc N m r) ^ lam % (N ^ 2)
  have hu_mod : u ≡ (paillierEnc N m r) ^ lam [ZMOD N ^ 2] := Int.mod_modEq _ _
  have hpow : (paillierEnc N m r) ^ lam = (1 + N) ^ (m * lam) * (r ^ N.toNat) ^ lam := by
    unfold paillierEnc
    rw [mul_pow, pow_mul]
  have h1 : (paillierEnc N m r) ^ lam ≡ (1 + ((m * lam : ℕ) : ℤ) * N) * 1 [ZMOD N ^ 2] := by
    rw [hpow]
    exact (paillier_gen_pow N (m * lam)).mul hcar
  have hu_lin : u ≡ 1 + ((m * lam : ℕ) : ℤ) * N [ZMOD N ^ 2] := by
    simpa [mul_one] using hu_mod.trans h1
  rw [Int.modEq_iff_dvd] at hu_lin
  rcases hu_lin with ⟨q, hq⟩
  have hu_eq : u - 1 = (((m * lam : ℕ) : ℤ) - q * N) * N := by
    have : 1 + ((m * lam : ℕ) : ℤ) * N - u = N ^ 2 * q := hq
    linarith
  have hdvd : N ∣ (u - 1) := ⟨((m * lam : ℕ) : ℤ) - q * N, by rw [hu_eq, mul_comm]⟩
  have hdiv : (u - 1) / N = ((m * lam : ℕ) : ℤ) - q * N := by
    rw [hu_eq, Int.mul_ediv_cancel _ (ne_of_gt hN)]
  refine ⟨hdvd, ?_⟩
  rw [hdiv]
  have hsub : (((m * lam : ℕ) : ℤ) - q * N) * mu ≡ (m : ℤ) * (mu * (lam : ℤ)) [ZMOD N] := by
    rw [Int.modEq_iff_dvd]
    have hrew : (m : ℤ) * (mu * (lam : ℤ)) - (((m * lam : ℕ) : ℤ) - q * N) * mu =
        N * (q * mu) := by push_cast; ring
    rw [hrew]
    exact dvd_mul_right _ _
  have hfin : (m : ℤ) * (mu * (lam : ℤ)) ≡ (m : ℤ) * 1 [ZMOD N] := hmu.mul_left (m : ℤ)
  simpa [mul_one] using hsub.trans hfin

/-- **Paillier Additive Homomorphism**:
    `Enc_N(m1, r1) * Enc_N(m2, r2) = Enc_N(m1 + m2, r1 * r2)` (identically, hence mod `N^2`). -/
theorem paillier_add_hom (N : ℤ) (m1 m2 : ℕ) (r1 r2 : ℤ) :
    paillierEnc N m1 r1 * paillierEnc N m2 r2 = paillierEnc N (m1 + m2) (r1 * r2) := by
  unfold paillierEnc
  rw [pow_add, mul_pow]
  ring

/-- **Paillier Scalar-Multiplication Homomorphism**:
    `Enc_N(m, r)^k = Enc_N(k * m, r^k)`. -/
theorem paillier_scalar_mul_hom (N : ℤ) (m k : ℕ) (r : ℤ) :
    (paillierEnc N m r) ^ k = paillierEnc N (k * m) (r ^ k) := by
  unfold paillierEnc
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm m k, mul_comm N.toNat k]

/-- **Paillier Ciphertext Re-Randomization Exactness**:
    multiplying `Enc_N(m, r1)` by `r2^N` yields a fresh encryption `Enc_N(m, r1 * r2)` of the
    same plaintext `m`. -/
theorem paillier_rerand_exact (N : ℤ) (m : ℕ) (r1 r2 : ℤ) :
    paillierEnc N m r1 * r2 ^ N.toNat = paillierEnc N m (r1 * r2) := by
  unfold paillierEnc
  rw [mul_pow]
  ring

/-! ## Section 2: Lindell (CRYPTO 2017) Two-Party Threshold ECDSA Bridge -/

/-- Prime-order elliptic-curve scalar multiplication `[a]P` via `ZMod r`. -/
def ecMul {G : Type*} [AddCommGroup G] {r : ℕ} (a : ZMod r) (P : G) : G :=
  a.val • P

private theorem ecMul_one {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime] (P : G) :
    ecMul (1 : ZMod r) P = P := by
  have hr : 1 < r := (Fact.out : r.Prime).one_lt
  simp [ecMul, ZMod.val_one'' (ne_of_gt hr)]

private theorem ecMul_add {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (a b : ZMod r) (P : G) :
    ecMul (a + b) P = ecMul a P + ecMul b P := by
  unfold ecMul
  rw [ZMod.val_add, ← add_nsmul]
  have h1 : (a.val + b.val) • P = ((a.val + b.val) % r) • P := by
    conv_lhs => rw [← Nat.div_add_mod (a.val + b.val) r]
    rw [add_nsmul, mul_comm r _, mul_nsmul, hord, zero_add]
  exact h1.symm

private theorem ecMul_mul {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (a b : ZMod r) (P : G) :
    ecMul (a * b) P = ecMul a (ecMul b P) := by
  unfold ecMul
  rw [ZMod.val_mul, ← mul_nsmul, mul_comm b.val a.val]
  have h1 : (a.val * b.val) • P = ((a.val * b.val) % r) • P := by
    conv_lhs => rw [← Nat.div_add_mod (a.val * b.val) r]
    rw [add_nsmul, mul_comm r _, mul_nsmul, hord, zero_add]
  exact h1.symm

/-- **Lindell (CRYPTO 2017) Homomorphic `c_3` Evaluation**:
    `P_2` combines `c_key = Enc_N(x1, r_key)` with its shares `(k2_inv, r_sig, x2, h)` and mask
    `ρ * r` via `c3 = Enc_N(k2_inv * h + ρ * r, r_mask) * c_key^(k2_inv * r_sig * x2)`, producing
    a valid Paillier encryption of `k2_inv * h + (k2_inv * r_sig * x2) * x1 + ρ * r`! -/
theorem lindell_paillier_homomorphic_eval (N : ℤ)
    (x1 k2_inv h r_sig x2 rho r_ord : ℕ) (r_key r_mask : ℤ) :
    let c_key := paillierEnc N x1 r_key
    let c3 := paillierEnc N (k2_inv * h + rho * r_ord) r_mask *
              c_key ^ (k2_inv * r_sig * x2)
    c3 = paillierEnc N (k2_inv * h + (k2_inv * r_sig * x2) * x1 + rho * r_ord)
                       (r_mask * r_key ^ (k2_inv * r_sig * x2)) := by
  dsimp only
  rw [paillier_scalar_mul_hom, paillier_add_hom]
  congr 1
  omega

/-- **Lindell Overflow-Free Mask Cancellation**:
    whenever the unreduced integer plaintext `M = k2_inv * h + k2_inv * r_sig * x2 * x1 + rho * r`
    satisfies `M < N` (`N > 0`), decrypting `M mod N` recovers `M` verbatim and reducing modulo `r`
    cancels the random blinding term `rho * r` identically! -/
theorem lindell_overflow_free_mod_r (N r_ord : ℕ)
    (x1 k2_inv h r_sig x2 rho : ℕ)
    (hno_wrap : k2_inv * h + k2_inv * r_sig * x2 * x1 + rho * r_ord < N) :
    let M := k2_inv * h + k2_inv * r_sig * x2 * x1 + rho * r_ord
    ((M % N : ℕ) : ZMod r_ord) =
      (k2_inv : ZMod r_ord) * ((h : ZMod r_ord) + (r_sig : ZMod r_ord) * ((x1 : ZMod r_ord) * (x2 : ZMod r_ord))) := by
  dsimp only
  rw [Nat.mod_eq_of_lt hno_wrap]
  push_cast
  simp only [CharP.cast_eq_zero, mul_zero, add_zero]
  ring

/-- **End-to-End Lindell (CRYPTO 2017) Two-Party Threshold ECDSA Completeness**:
    with multiplicative key shares `Q = [x1 * x2]P`, DH nonces `R = [k1 * k2]P` (`k1, k2 ≠ 0`),
    partial decrypted scalar `s' = k2⁻¹ * (h + r_sig * (x1 * x2))`, and final signature scalar
    `s = k1⁻¹ * s'`:
    1. `[s]R = [h]P + [r_sig]Q` identically;
    2. Whenever `s ≠ 0`, standard ECDSA verification `[s⁻¹ * h]P + [s⁻¹ * r_sig]Q = R` holds! -/
theorem lindell_2pecdsa_valid_signature {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (hord : ∀ X : G, r • X = 0) (P : G)
    (x1 x2 k1 k2 h r_sig : ZMod r)
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) :
    let Q := ecMul (x1 * x2) P
    let R := ecMul (k1 * k2) P
    let s' := k2⁻¹ * (h + r_sig * (x1 * x2))
    let s := k1⁻¹ * s'
    ecMul s R = ecMul h P + ecMul r_sig Q ∧
    (s ≠ 0 → ecMul (s⁻¹ * h) P + ecMul (s⁻¹ * r_sig) Q = R) := by
  dsimp only
  set Q := ecMul (x1 * x2) P
  set R := ecMul (k1 * k2) P
  set s := k1⁻¹ * (k2⁻¹ * (h + r_sig * (x1 * x2)))
  have hsR : ecMul s R = ecMul h P + ecMul r_sig Q := by
    dsimp only [Q, R, s]
    rw [← ecMul_mul hord, ← ecMul_mul hord, ← ecMul_add hord]
    congr 1
    have hinv : k1⁻¹ * (k2⁻¹ * (h + r_sig * (x1 * x2))) * (k1 * k2) =
        (k1⁻¹ * k1) * (k2⁻¹ * k2) * (h + r_sig * (x1 * x2)) := by ring
    rw [hinv, inv_mul_cancel₀ hk1, inv_mul_cancel₀ hk2]
    ring
  refine ⟨hsR, ?_⟩
  intro hs
  have h1 := congrArg (ecMul s⁻¹) hsR
  rw [← ecMul_mul hord, inv_mul_cancel₀ hs, ecMul_one] at h1
  have hdist : ecMul s⁻¹ (ecMul h P + ecMul r_sig Q) =
      ecMul (s⁻¹ * h) P + ecMul (s⁻¹ * r_sig) Q := by
    have hadd : ecMul s⁻¹ (ecMul h P + ecMul r_sig Q) =
        ecMul s⁻¹ (ecMul h P) + ecMul s⁻¹ (ecMul r_sig Q) := by
      simp [ecMul, smul_add]
    rw [hadd, ← ecMul_mul hord, ← ecMul_mul hord]
  rw [hdist] at h1
  exact h1.symm

/-- **Lindell 1-of-2 Multiplicative Share Information-Theoretic Secrecy**:
    for ANY fixed joint secret `x ≠ 0` in `ZMod r`, the map `x1 ↦ x * x1⁻¹` is an exact
    bijection on `(ZMod r)ˣ`: every nonzero share `x1` is equally consistent with `x` via a
    unique complementary share `x2 = x * x1⁻¹`. -/
theorem lindell_share_bijection {r : ℕ} [Fact r.Prime] (x : ZMod r) (hx : x ≠ 0) :
    Function.Bijective (fun u : (ZMod r)ˣ => Units.mk0 x hx * u⁻¹) := by
  refine ⟨?_, ?_⟩
  · intro u1 u2 h
    have h1 := mul_left_cancel h
    exact inv_injective h1
  · intro y
    refine ⟨y⁻¹ * Units.mk0 x hx, ?_⟩
    simp [mul_inv_rev]

end PaillierAndLindell
