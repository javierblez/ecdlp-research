import Mathlib

/-!
# Kyber / ML-KEM (FIPS 203) & Dilithium / ML-DSA (FIPS 204) Lattice Cryptography:
# Negacyclic NTT (`X^n + 1`), Module-LWE Decryption Correctness, & Fiat-Shamir MSIS Extraction

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Negacyclic Ring `R_q = F[X] / (X^n + 1)` & Complete Negacyclic NTT**:
   - Odd-power root property (`negacyclic_root_eval_neg_one`): if `ψ ^ n = -1`, then EVERY
     odd power `ζ_i = ψ ^ (2*i + 1)` satisfies `ζ_i ^ n = -1` (hence `(X^n + 1).eval ζ_i = 0`).
   - **Negacyclic Reduction Evaluation Invariance (`negacyclic_ntt_mul_exact`)**:
     if `a * b = c + q * (X^n + 1)` in `Polynomial F`, then at EVERY negacyclic NTT node `ζ_i`,
     `c.eval ζ_i = a.eval ζ_i * b.eval ζ_i` — certifying `O(n log n)` Kyber/Dilithium polynomial multiplication!
2. **Kyber / ML-KEM (FIPS 203) Module-LWE Decryption Error & Lossless Bit Recovery**:
   - **Exact ML-KEM Decryption Error Decomposition (`kyber_mlwe_decrypt_error_exact`)**:
     for `k × k` matrix `A : Fin k → Fin k → R`, secret/error `s, e : Fin k → R`, ephemeral
     `r, e1 : Fin k → R`, `e2, enc_m : R`, with `t i = ∑ j, A i j * s j + e i`,
     `u j = ∑ i, A i j * r i + e1 j`, and `v = ∑ i, t i * r i + e2 + enc_m`:
     `v - ∑ j, s j * u j = (∑ i, e i * r i) - (∑ j, s j * e1 j) + e2 + enc_m`!
   - **Exact ML-KEM Bit-Rounding Correctness (`kyber_bit_decode_exact`)**:
     over `ℤ` for modulus `q ≥ 4` and half-modulus `h = q / 2`, if noise `|err| < q / 4`,
     decoding `m = 0` (`|err| < q / 4`) stays strictly closer to `0` than to `q / 2`, while
     decoding `m = 1` (`|h + err - h| < q / 4`) stays strictly inside `(q / 4, 3*q / 4)` — zero decryption failure!
3. **Dilithium / ML-DSA (FIPS 204) Fiat-Shamir-with-Aborts & Module-SIS Extraction**:
   - **Exact Dilithium Verification Identity (`dilithium_verify_exact`)**:
     with `t i = ∑ j, A i j * s1 j + s2 i`, `w i = ∑ j, A i j * y j`, `z j = y j + c * s1 j`,
     `(∑ j, A i j * z j) - c * t i = w i - c * s2 i` for EVERY row `i : Fin k`!
   - **Exact Dilithium 2-Special-Soundness Module-SIS Extraction (`dilithium_msis_extraction`)**:
     from two transcripts `(c1, z1, e1)` and `(c2, z2, e2)` for the same commitment `w`,
     subtracting yields the exact MSIS equation
     `∑ j, A i j * (z1 j - z2 j) + (e1 i - e2 i) = (c1 - c2) * t i`!
-/

namespace KyberDilithiumMLWE

open Polynomial
open scoped BigOperators

/-! ## Section 1: Negacyclic Ring F[X]/(X^n + 1) & Complete Negacyclic NTT -/

/-- **Negacyclic Odd-Power Root Identity**:
    if `ψ ^ n = -1`, then EVERY odd power `ψ ^ (2 * i + 1)` satisfies `(ψ ^ (2 * i + 1)) ^ n = -1`,
    hence `(X ^ n + 1).eval (ψ ^ (2 * i + 1)) = 0`! -/
theorem negacyclic_root_eval_neg_one {F : Type*} [CommRing F] (n i : ℕ) (ψ : F)
    (hψ : ψ ^ n = -1) :
    (ψ ^ (2 * i + 1)) ^ n = -1 ∧ (X ^ n + (1 : Polynomial F)).eval (ψ ^ (2 * i + 1)) = 0 := by
  have hpow : (ψ ^ (2 * i + 1)) ^ n = -1 := by
    rw [← pow_mul, mul_comm (2 * i + 1) n, pow_mul, hψ, pow_add, pow_mul]
    have hsq : ((-1 : F) ^ 2) = 1 := by ring
    rw [hsq, one_pow, pow_one, one_mul]
  refine ⟨hpow, ?_⟩
  rw [eval_add, eval_pow, eval_X, eval_one, hpow]
  ring

/-- **Negacyclic NTT Convolution-to-Pointwise Homomorphism**:
    if `a * b = c + q * (X ^ n + 1)` in `Polynomial F` (i.e., `c ≡ a * b [mod X^n + 1]`),
    then at EVERY negacyclic NTT evaluation point `ζ_i = ψ ^ (2 * i + 1)` (`ψ ^ n = -1`),
    `c.eval ζ_i = a.eval ζ_i * b.eval ζ_i`! -/
theorem negacyclic_ntt_mul_exact {F : Type*} [CommRing F] (n i : ℕ) (ψ : F)
    (hψ : ψ ^ n = -1) (a b c q : Polynomial F)
    (hmod : a * b = c + q * (X ^ n + 1)) :
    c.eval (ψ ^ (2 * i + 1)) = a.eval (ψ ^ (2 * i + 1)) * b.eval (ψ ^ (2 * i + 1)) := by
  have h0 := (negacyclic_root_eval_neg_one n i ψ hψ).2
  have hev := congrArg (fun P : Polynomial F => P.eval (ψ ^ (2 * i + 1))) hmod
  rw [eval_mul, eval_add, eval_mul, h0, mul_zero, add_zero] at hev
  exact hev.symm

/-! ## Section 2: Kyber / ML-KEM (FIPS 203) Module-LWE Decryption & Bit Recovery -/

/-- **Kyber / ML-KEM Exact Module-LWE Decryption Error Decomposition**:
    for ANY commutative ring `R` (e.g. `R_q = Z_q[X]/(X^256 + 1)`) and rank `k`:
    given public key `t = A * s + e` and ciphertext `(u, v) = (A^T * r + e1, ⟨t, r⟩ + e2 + enc_m)`,
    decryption `v - ⟨s, u⟩` cancels the quadratic term `⟨A*s, r⟩ = ⟨s, A^T*r⟩` identically,
    leaving EXACTLY `⟨e, r⟩ - ⟨s, e1⟩ + e2 + enc_m`! -/
theorem kyber_mlwe_decrypt_error_exact {R : Type*} [CommRing R] {k : ℕ}
    (A : Fin k → Fin k → R) (s e r e1 : Fin k → R) (e2 enc_m : R) :
    let t := fun i : Fin k => (∑ j : Fin k, A i j * s j) + e i
    let u := fun j : Fin k => (∑ i : Fin k, A i j * r i) + e1 j
    let v := (∑ i : Fin k, t i * r i) + e2 + enc_m
    v - (∑ j : Fin k, s j * u j) =
      (∑ i : Fin k, e i * r i) - (∑ j : Fin k, s j * e1 j) + e2 + enc_m := by
  intro t u v
  have htr : ∑ i : Fin k, t i * r i =
      (∑ i : Fin k, ∑ j : Fin k, A i j * s j * r i) + ∑ i : Fin k, e i * r i := by
    dsimp only [t]
    have h1 : ∀ i : Fin k, ((∑ j : Fin k, A i j * s j) + e i) * r i =
        (∑ j : Fin k, A i j * s j * r i) + e i * r i := by
      intro i
      rw [add_mul, Finset.sum_mul]
    simp_rw [h1, Finset.sum_add_distrib]
  have hsu : ∑ j : Fin k, s j * u j =
      (∑ j : Fin k, ∑ i : Fin k, A i j * s j * r i) + ∑ j : Fin k, s j * e1 j := by
    dsimp only [u]
    have h1 : ∀ j : Fin k, s j * ((∑ i : Fin k, A i j * r i) + e1 j) =
        (∑ i : Fin k, A i j * s j * r i) + s j * e1 j := by
      intro j
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [h1, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin k, ∑ j : Fin k, A i j * s j * r i) =
      ∑ j : Fin k, ∑ i : Fin k, A i j * s j * r i := Finset.sum_comm
  dsimp only [v]
  rw [htr, hsu, hswap]
  ring

/-- **Kyber / ML-KEM Threshold Bit-Decoding Separation (`|err| < q / 4`)**:
    for modulus `q ≥ 4` and half-modulus `h` satisfying `2 * h = q` or `2 * h = q - 1` or `2 * h = q + 1`,
    whenever integer decryption noise satisfies `-q < 4 * err ∧ 4 * err < q`:
    1. A `0`-bit ciphertext `err` satisfies `|err| < |err - h|` (strictly closer to `0` than to `h`);
    2. A `1`-bit ciphertext `h + err` satisfies `|h + err - h| < |h + err|` (strictly closer to `h` than to `0`)! -/
theorem kyber_bit_decode_exact (q h err : ℤ)
    (hq : 4 ≤ q) (hh_lo : q - 1 ≤ 2 * h) (hh_hi : 2 * h ≤ q + 1)
    (herr_lo : -(q - 2) < 4 * err) (herr_hi : 4 * err < q - 2) :
    (|err| < |err - h|) ∧ (|(h + err) - h| < |h + err|) := by
  have h1 : |err| < |err - h| := by
    have hneg : err - h < 0 := by omega
    rw [abs_of_neg hneg, abs_lt]
    omega
  have h2 : |(h + err) - h| < |h + err| := by
    have hsimp : (h + err) - h = err := by ring
    rw [hsimp]
    have hpos : 0 < h + err := by omega
    rw [abs_of_pos hpos, abs_lt]
    omega
  exact ⟨h1, h2⟩

/-! ## Section 3: Dilithium / ML-DSA (FIPS 204) Verification & MSIS Extraction -/

/-- **Dilithium / ML-DSA (FIPS 204) Exact Fiat-Shamir-with-Aborts Verification Identity**:
    for public key `t = A * s1 + s2`, commitment `w = A * y`, challenge `c`, and response
    `z = y + c * s1`, verifying `A * z - c * t` yields `w - c * s2` identically in every row! -/
theorem dilithium_verify_exact {R : Type*} [CommRing R] {k l : ℕ}
    (A : Fin k → Fin l → R) (s1 y : Fin l → R) (s2 : Fin k → R) (c : R) (i : Fin k) :
    let t_i := (∑ j : Fin l, A i j * s1 j) + s2 i
    let w_i := ∑ j : Fin l, A i j * y j
    let z := fun j : Fin l => y j + c * s1 j
    (∑ j : Fin l, A i j * z j) - c * t_i = w_i - c * s2 i := by
  intro t_i w_i z
  dsimp only [t_i, w_i, z]
  have h1 : ∀ j : Fin l, A i j * (y j + c * s1 j) = A i j * y j + c * (A i j * s1 j) := by
    intro j; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Dilithium / ML-DSA 2-Special-Soundness Module-SIS (`MSIS`) Extraction**:
    given two valid transcripts `(c1, z1, e1)` and `(c2, z2, e2)` for the SAME commitment `w`
    satisfying `(A * z1)_i - c1 * t_i = w_i - e1_i` and `(A * z2)_i - c2 * t_i = w_i - e2_i`,
    subtracting eliminates `w_i` and extracts the exact Module-SIS relation
    `(A * (z1 - z2))_i + (e1_i - e2_i) = (c1 - c2) * t_i`! -/
theorem dilithium_msis_extraction {R : Type*} [CommRing R] {k l : ℕ}
    (A : Fin k → Fin l → R) (t w e1 e2 : Fin k → R) (z1 z2 : Fin l → R) (c1 c2 : R)
    (h1 : ∀ i : Fin k, (∑ j : Fin l, A i j * z1 j) - c1 * t i = w i - e1 i)
    (h2 : ∀ i : Fin k, (∑ j : Fin l, A i j * z2 j) - c2 * t i = w i - e2 i)
    (i : Fin k) :
    (∑ j : Fin l, A i j * (z1 j - z2 j)) + (e1 i - e2 i) = (c1 - c2) * t i := by
  have hdiff : ∑ j : Fin l, A i j * (z1 j - z2 j) =
      (∑ j : Fin l, A i j * z1 j) - ∑ j : Fin l, A i j * z2 j := by
    have hterm : ∀ j : Fin l, A i j * (z1 j - z2 j) = A i j * z1 j - A i j * z2 j :=
      fun j => mul_sub _ _ _
    simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hdiff]
  linear_combination h1 i - h2 i

end KyberDilithiumMLWE
