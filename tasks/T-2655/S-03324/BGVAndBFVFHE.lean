import Mathlib

/-!
# BGV (ITCS 2012) & BFV (2012) Ring-LWE Fully Homomorphic Encryption:
# Homomorphic Add/Mul, Tensor Relinearization, Key Switching, & Exact BFV Rounding in Lean 4

Self-contained machine-checked formalization of the two canonical second-generation RLWE
Fully Homomorphic Encryption (FHE) schemes over arbitrary commutative rings `R` (modeling
cyclotomic rings `ℤ[X] / (X^N + 1)`):

1. **BGV (Brakerski-Gentry-Vaikuntanathan, ITCS 2012)** (`c0 + c1 * s = m + t * e`):
   - **Fresh Public-Key Encryption Invariant (`bgv_encrypt_invariant`)**:
     `c0 + c1 * s = m + t * (e_pk * u + e0 + e1 * s)`.
   - **Homomorphic Addition (`bgv_homomorphic_add`)**:
     `(c0 + c0') + (c1 + c1') * s = (m + m') + t * (e + e')`.
   - **Homomorphic Tensor Multiplication (`bgv_homomorphic_mul_tensor`)**:
     `d0 + d1 * s + d2 * s^2 = m * m' + t * (m * e' + m' * e + t * e * e')`.
   - **Degree-2 → Degree-1 Relinearization (`bgv_relinearization_exact`)**:
     using evaluation key `(rk0, rk1)` with `rk0 + rk1 * s = s^2 + t * e_rk`,
     `(d0 + d2 * rk0) + (d1 + d2 * rk1) * s = (d0 + d1 * s + d2 * s^2) + t * (d2 * e_rk)`.
   - **General Key Switching `s1 → s2` (`bgv_key_switching_exact`)**:
     using switching key `(ks0, ks1)` with `ks0 + ks1 * s2 = s1 + t * e_ks`,
     `(c0 + c1 * ks0) + (c1 * ks1) * s2 = (c0 + c1 * s1) + t * (c1 * e_ks)`.

2. **BFV (Brakerski / Fan-Vercauteren, 2012)** (`c0 + c1 * s = Δ * m + e`):
   - **Fresh Encryption & Homomorphic Addition (`bfv_encrypt_and_add_exact`)**.
   - **Exact Lossless BFV Threshold Rounding Decryption (`bfv_exact_rounding_decrypt`)**:
     for ANY scale factor `Δ > 0`, message `m : ℤ`, and noise `e : ℤ` satisfying
     `-Δ ≤ 2 * e ∧ 2 * e < Δ` (i.e. `|e| < Δ / 2`), computing `(2 * (Δ * m + e) + Δ) / (2 * Δ)`
     in `ℤ` recovers **`m` EXACTLY**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace BGVBFVFHE

/-! ### Section 1: BGV (ITCS 2012) RLWE Fully Homomorphic Encryption -/

/-- **BGV Fresh Public-Key Encryption Invariant**:
    given public key `(b, a)` satisfying `b + a * s = t * e_pk`, fresh ciphertext
    `c0 = b * u + t * e0 + m`, `c1 = a * u + t * e1` satisfies
    `c0 + c1 * s = m + t * (e_pk * u + e0 + e1 * s)` over ANY commutative ring `R`. -/
theorem bgv_encrypt_invariant {R : Type*} [CommRing R]
    (s t a b e_pk u e0 e1 m : R) (hpk : b + a * s = t * e_pk) :
    let c0 : R := b * u + t * e0 + m
    let c1 : R := a * u + t * e1
    c0 + c1 * s = m + t * (e_pk * u + e0 + e1 * s) := by
  intro c0 c1
  dsimp only [c0, c1]
  linear_combination u * hpk

/-- **BGV Homomorphic Addition**:
    componentwise addition of two BGV ciphertexts adds plaintexts and noises linearly. -/
theorem bgv_homomorphic_add {R : Type*} [CommRing R]
    (s t c0 c1 c0' c1' m m' e e' : R)
    (h1 : c0 + c1 * s = m + t * e) (h2 : c0' + c1' * s = m' + t * e') :
    (c0 + c0') + (c1 + c1') * s = (m + m') + t * (e + e') := by
  linear_combination h1 + h2

/-- **BGV Homomorphic Tensor-Product Multiplication**:
    forming the degree-2 tensor ciphertext `(d0, d1, d2) = (c0 * c0', c0 * c1' + c1 * c0', c1 * c1')`
    produces the exact product plaintext `m * m'` with noise `m * e' + m' * e + t * e * e'`. -/
theorem bgv_homomorphic_mul_tensor {R : Type*} [CommRing R]
    (s t c0 c1 c0' c1' m m' e e' : R)
    (h1 : c0 + c1 * s = m + t * e) (h2 : c0' + c1' * s = m' + t * e') :
    let d0 : R := c0 * c0'
    let d1 : R := c0 * c1' + c1 * c0'
    let d2 : R := c1 * c1'
    d0 + d1 * s + d2 * s ^ 2 = m * m' + t * (m * e' + m' * e + t * e * e') := by
  intro d0 d1 d2
  dsimp only [d0, d1, d2]
  have hprod : (c0 + c1 * s) * (c0' + c1' * s) = (m + t * e) * (m' + t * e') := by
    rw [h1, h2]
  linear_combination hprod

/-- **BGV Degree-2 → Degree-1 Relinearization Exactness**:
    given an evaluation key `(rk0, rk1)` satisfying `rk0 + rk1 * s = s ^ 2 + t * e_rk`,
    relinearizing `(d0, d1, d2)` into `(d0 + d2 * rk0, d1 + d2 * rk1)` preserves the exact
    decryption value modulo `t` with additive relinearization noise `t * (d2 * e_rk)`! -/
theorem bgv_relinearization_exact {R : Type*} [CommRing R]
    (s t d0 d1 d2 rk0 rk1 e_rk : R)
    (hrk : rk0 + rk1 * s = s ^ 2 + t * e_rk) :
    (d0 + d2 * rk0) + (d1 + d2 * rk1) * s =
      (d0 + d1 * s + d2 * s ^ 2) + t * (d2 * e_rk) := by
  linear_combination d2 * hrk

/-- **BGV Key Switching (`s1 → s2`) Exactness**:
    given a key-switching hint `(ks0, ks1)` with `ks0 + ks1 * s2 = s1 + t * e_ks`,
    converting `(c0, c1)` (under `s1`) to `(c0 + c1 * ks0, c1 * ks1)` (under `s2`) preserves
    the exact plaintext modulo `t` with noise shift `t * (c1 * e_ks)`. -/
theorem bgv_key_switching_exact {R : Type*} [CommRing R]
    (s1 s2 t c0 c1 ks0 ks1 e_ks : R)
    (hks : ks0 + ks1 * s2 = s1 + t * e_ks) :
    (c0 + c1 * ks0) + (c1 * ks1) * s2 = (c0 + c1 * s1) + t * (c1 * e_ks) := by
  linear_combination c1 * hks

/-! ### Section 2: BFV (2012) Scale-Invariant FHE -/

/-- **BFV Public-Key Encryption & Homomorphic Addition Invariants**:
    with public key `b + a * s = e_pk` and message scaling `Δ`, fresh BFV encryption satisfies
    `c0 + c1 * s = Δ * m + (e_pk * u + e0 + e1 * s)` and ciphertext addition preserves scale `Δ`. -/
theorem bfv_encrypt_and_add_exact {R : Type*} [CommRing R]
    (s Δ a b e_pk u e0 e1 m c0' c1' m' e' : R)
    (hpk : b + a * s = e_pk) (h2 : c0' + c1' * s = Δ * m' + e') :
    let c0 : R := b * u + e0 + Δ * m
    let c1 : R := a * u + e1
    c0 + c1 * s = Δ * m + (e_pk * u + e0 + e1 * s) ∧
    (c0 + c0') + (c1 + c1') * s = Δ * (m + m') + ((e_pk * u + e0 + e1 * s) + e') := by
  intro c0 c1
  dsimp only [c0, c1]
  exact ⟨by linear_combination u * hpk, by linear_combination u * hpk + h2⟩

/-- **BFV Exact Threshold Rounding Decryption (`|e| < Δ / 2 → Exact Recovery`)**:
    for ANY scale factor `Δ > 0`, integer plaintext `m : ℤ`, and noise `e : ℤ` satisfying
    `-Δ ≤ 2 * e` and `2 * e < Δ`, integer nearest-rounding `(2 * (Δ * m + e) + Δ) / (2 * Δ)`
    recovers **`m` EXACTLY**! -/
theorem bfv_exact_rounding_decrypt (Δ m e : ℤ) (hΔ : 0 < Δ)
    (hlo : -Δ ≤ 2 * e) (hhi : 2 * e < Δ) :
    (2 * (Δ * m + e) + Δ) / (2 * Δ) = m := by
  have h2Δ : 0 < 2 * Δ := by omega
  have hrew : 2 * (Δ * m + e) + Δ = (2 * Δ) * m + (2 * e + Δ) := by ring
  rw [hrew]
  have hdiv := Int.mul_ediv_add_emod ((2 * Δ) * m + (2 * e + Δ)) (2 * Δ)
  have hrem_lo : 0 ≤ ((2 * Δ) * m + (2 * e + Δ)) % (2 * Δ) :=
    Int.emod_nonneg _ (ne_of_gt h2Δ)
  have hrem_hi : ((2 * Δ) * m + (2 * e + Δ)) % (2 * Δ) < 2 * Δ :=
    Int.emod_lt_of_pos _ h2Δ
  set q := ((2 * Δ) * m + (2 * e + Δ)) / (2 * Δ)
  set r := ((2 * Δ) * m + (2 * e + Δ)) % (2 * Δ)
  have hdiff : (2 * Δ) * (q - m) = (2 * e + Δ) - r := by linear_combination hdiv
  have hlt1 : (2 * Δ) * (q - m) < 2 * Δ := by omega
  have hgt1 : -(2 * Δ) < (2 * Δ) * (q - m) := by omega
  have hqm_le : q - m ≤ 0 := by nlinarith
  have hqm_ge : 0 ≤ q - m := by nlinarith
  omega

end BGVBFVFHE
