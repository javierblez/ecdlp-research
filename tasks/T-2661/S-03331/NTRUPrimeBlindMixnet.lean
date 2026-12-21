import Mathlib

/-!
# Streamlined NTRU Prime (`X^p - X - 1`), ElGamal Re-Randomizable Mixnets, &
# Blind Schnorr Signatures in Lean 4 + Mathlib

Self-contained machine-checked formalization of three cryptographic constructions:

1. **Streamlined NTRU Prime (Bernstein-Chuengsatiansup-Lange-van Vredendaal)**:
   - **Exact NTRU Prime Decryption Equation (`ntru_prime_decrypt_step`)**:
     over ANY commutative ring `R`, with `h * (3 * f) = g`, ciphertext `c = h * r + m`
     satisfies **`3 * f * c = g * r + 3 * f * m`**!
   - **Characteristic-3 Exact Recovery (`ntru_prime_char3_recover`)**:
     in any characteristic-3 ring `R3` (`∀ x : R3, x + x + x = 0`, modeling `F_3[X] / (X^p - X - 1)`),
     if `g_inv * g = 1`, then **`g_inv * (g * r + 3 * f * m) = r`**!
   - **Irreducible Trinomial Evaluation Homomorphism (`ntru_prime_trinomial_eval`)**:
     at any root `ω` of `X^p - X - 1` (`ω ^ p = ω + 1`), reducing `P * Q` mod `X^p - X - 1`
     preserves exact evaluation `R_rem.eval ω = P.eval ω * Q.eval ω`.

2. **ElGamal Re-Randomizable Mixnets (Chaum 1981 / Jakobsson-Juels)**:
   - **Single-Hop Re-Randomization Exact Plaintext Invariance (`elgamal_rerandomize_exact`)**:
     in any `[CommGroup G]` with `h = g ^ x`, re-randomizing `(c1, c2) = (g ^ r, m * h ^ r)` by
     `s : ℕ` yields `(g ^ (r + s), m * h ^ (r + s))`, decrypting identically to `m`!
   - **Multi-Hop `k`-Mixnode Re-Randomization Invariance (`elgamal_multihop_mixnet_exact`)**:
     inductive invariance across ANY list of mixnode randomnesses `ss : List ℕ`!

3. **Blind Schnorr Signatures (Okamoto 1992 / Schnorr 2001)**:
   - **Exact Blind-Sign / Unblind Verification Completeness (`blind_schnorr_unblind_exact`)**:
     in any `[Module F G]` with public key `Y = x • P`, commitment `R = k • P`, blinding factors
     `(α, β)`, blinded commitment `R' = R + α • P + β • Y`, blinded challenge `c'`, sent
     challenge `c = c' + β`, signer response `s = k + c * x`, and unblinded signature `s' = s + α`:
     **`s' • P = R' + c' • Y`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace NTRUPrimeBlindMixnet

open Polynomial

/-! ### Section 1: Streamlined NTRU Prime (`X^p - X - 1`) -/

/-- **Streamlined NTRU Prime Exact Decryption Step**:
    if `h * (3 * f) = g` in any commutative ring `R`, then `3 * f * (h * r + m) = g * r + 3 * f * m`. -/
theorem ntru_prime_decrypt_step {R : Type*} [CommRing R]
    (f g h r m : R) (hkey : h * (3 * f) = g) :
    3 * f * (h * r + m) = g * r + 3 * f * m := by
  linear_combination r * hkey

/-- **Streamlined NTRU Prime Characteristic-3 Recovery**:
    in any characteristic-3 ring `R3` (`∀ x : R3, x + x + x = 0`, modeling `F_3[X] / (X^p - X - 1)`),
    if `g_inv * g = 1`, then `g_inv * (g * r + 3 * f * m) = r`! -/
theorem ntru_prime_char3_recover {R3 : Type*} [CommRing R3]
    (hchar3 : ∀ x : R3, x + x + x = 0)
    (f g g_inv r m : R3) (hginv : g_inv * g = 1) :
    g_inv * (g * r + 3 * f * m) = r := by
  have h3zero : (3 : R3) * (f * m) = 0 := by
    calc (3 : R3) * (f * m) = (f * m) + (f * m) + (f * m) := by ring
      _ = 0 := hchar3 (f * m)
  calc g_inv * (g * r + 3 * f * m)
      = (g_inv * g) * r + g_inv * ((3 : R3) * (f * m)) := by ring
    _ = 1 * r + g_inv * 0 := by rw [hginv, h3zero]
    _ = r := by ring

/-- **NTRU Prime Trinomial (`X^p - X - 1`) Evaluation Homomorphism**:
    at any root `ω` satisfying `ω ^ p = ω + 1`, reducing `P * Q` modulo `X^p - X - 1`
    preserves evaluation: `R_rem.eval ω = P.eval ω * Q.eval ω`. -/
theorem ntru_prime_trinomial_eval {F : Type*} [CommRing F] (p : ℕ) (ω : F)
    (hω : ω ^ p = ω + 1) (P Q R_rem K : Polynomial F)
    (hmod : P * Q = R_rem + (X ^ p - X - 1) * K) :
    R_rem.eval ω = P.eval ω * Q.eval ω := by
  have hev := congrArg (Polynomial.eval ω) hmod
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one, hω] at hev
  have hzero : ω + 1 - ω - 1 = 0 := by ring
  rw [hzero, zero_mul, add_zero] at hev
  exact hev.symm

/-! ### Section 2: ElGamal Re-Randomizable Mixnets -/

/-- One mixnet hop re-randomizing an ElGamal ciphertext `(c1, c2)` with fresh scalar `s`. -/
def elgamalRerand {G : Type*} [CommGroup G] (g h : G) (s : ℕ) (ct : G × G) : G × G :=
  (ct.1 * g ^ s, ct.2 * h ^ s)

/-- ElGamal decryption `c2 * (c1 ^ x)⁻¹`. -/
def elgamalDec {G : Type*} [CommGroup G] (x : ℕ) (ct : G × G) : G :=
  ct.2 * (ct.1 ^ x)⁻¹

/-- **ElGamal Single-Hop Re-Randomization Plaintext Invariance**:
    for `h = g ^ x`, re-randomizing `(c1, c2)` by ANY `s : ℕ` leaves the decrypted plaintext
    IDENTICAL: `elgamalDec x (elgamalRerand g (g ^ x) s ct) = elgamalDec x ct`! -/
theorem elgamal_rerandomize_exact {G : Type*} [CommGroup G]
    (g : G) (x s : ℕ) (ct : G × G) :
    elgamalDec x (elgamalRerand g (g ^ x) s ct) = elgamalDec x ct := by
  rcases ct with ⟨c1, c2⟩
  unfold elgamalDec elgamalRerand
  dsimp only
  rw [mul_pow, mul_inv, ← pow_mul, ← pow_mul, mul_comm x s]
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]

/-- Multi-hop mixnet applying a list of mixnode re-randomization scalars `ss : List ℕ`. -/
def mixnetChain {G : Type*} [CommGroup G] (g h : G) : List ℕ → G × G → G × G
  | [], ct => ct
  | s :: ss, ct => mixnetChain g h ss (elgamalRerand g h s ct)

/-- **Multi-Hop Mixnet Plaintext Invariance**:
    passing an ElGamal encryption `(g ^ r, m * (g ^ x) ^ r)` through ANY number of mixnet
    re-randomization hops `ss : List ℕ` ALWAYS decrypts to the EXACT original message `m`! -/
theorem elgamal_multihop_mixnet_exact {G : Type*} [CommGroup G] (g : G) (x : ℕ) :
    ∀ (ss : List ℕ) (ct : G × G),
      elgamalDec x (mixnetChain g (g ^ x) ss ct) = elgamalDec x ct
  | [], _ => rfl
  | s :: ss, ct => by
    simp only [mixnetChain]
    rw [elgamal_multihop_mixnet_exact g x ss (elgamalRerand g (g ^ x) s ct),
        elgamal_rerandomize_exact g x s ct]

/-! ### Section 3: Blind Schnorr Signatures (Okamoto 1992 / Schnorr 2001) -/

/-- **Blind Schnorr Signature Exact Unblinding Verification Completeness**:
    in any `[Module F G]` with public key `Y = x • P`, signer nonce commitment `R = k • P`,
    user blinding factors `(α, β)`, blinded commitment `R' = R + α • P + β • Y`, blinded
    challenge `c'`, signer challenge `c = c' + β`, signer response `s = k + c * x`, and
    unblinded signature `s' = s + α`:
    **`s' • P = R' + c' • Y`**! -/
theorem blind_schnorr_unblind_exact {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P : G) (x k α β c' : F) :
    let Y : G := x • P
    let R : G := k • P
    let R' : G := R + α • P + β • Y
    let c : F := c' + β
    let s : F := k + c * x
    let s' : F := s + α
    s' • P = R' + c' • Y := by
  intro Y R R' c s s'
  dsimp only [Y, R, R', c, s, s']
  rw [smul_smul, smul_smul, ← add_smul, ← add_smul, ← add_smul]
  congr 1
  ring

end NTRUPrimeBlindMixnet
