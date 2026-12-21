import Mathlib

/-!
# CKKS (ASIACRYPT 2017) Approximate Arithmetic FHE, Regev (STOC 2005) LWE Encryption, &
# Ajtai (STOC 1996) SIS Collision-Resistant Lattice Hash in Lean 4 + Mathlib

Self-contained machine-checked formalization of three foundational lattice-cryptography papers:

1. **CKKS (Cheon-Kim-Kim-Song, ASIACRYPT 2017) Approximate Arithmetic FHE**:
   - **Approximate Add & Tensor-Mul Homomorphisms (`ckks_add_mul_approx`)**.
   - **Exact Rescaling Error Bound (`ckks_rescaling_error_bound`)**: dividing a scaled product
     `v = Δ^2 * m + e` by `Δ > 0` with rounding error `δ` satisfies
     `|v / Δ + δ - Δ * m| ≤ |e| / Δ + |δ|` in `ℚ`!
   - **Canonical Embedding SIMD Slot Homomorphism (`ckks_canonical_embedding_simd`)**:
     evaluating at `2N`-th roots `ζ_j` (`(ζ_j)^N = -1`) turns negacyclic polynomial arithmetic
     modulo `X^N + 1` into exact slot-wise SIMD addition and multiplication!

2. **Regev (STOC 2005) Plain-LWE Public-Key Cryptosystem**:
   - **Exact LWE Decryption Decomposition (`regev_lwe_decrypt_exact`)**:
     with `b = A *ᵥ s + e_pk`, `u = r ᵥ* A`, `v = dotProduct r b + m_scaled`:
     **`v - dotProduct u s = m_scaled + dotProduct r e_pk`**!
   - **Exact Bit-Recovery Threshold (`regev_bit_recovery_exact`)**:
     for `h > 0` and noise `2 * |e| < h`, bit `false` (`0 + e`) is strictly closer to `0` than
     to `h`, while bit `true` (`h + e`) is strictly closer to `h` than to `0`!

3. **Ajtai (STOC 1996) SIS Collision-Resistant Lattice Hash**:
   - **Exact Collision → Short Integer Solution (SIS) Reduction (`ajtai_collision_to_sis`)**:
     any collision `x ≠ y` with `∀ i, |x i| ≤ B`, `∀ i, |y i| ≤ B`, and
     `∀ r, (q : ℤ) ∣ (A *ᵥ x) r - (A *ᵥ y) r` yields `z = x - y ≠ 0` satisfying
     `∀ r, (q : ℤ) ∣ (A *ᵥ z) r` AND `∀ i, |z i| ≤ 2 * B`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace CKKSRegevAjtai

open Matrix Polynomial

private lemma dotProduct_vecMul_eq {R : Type*} [CommRing R] {m n : ℕ}
    (r : Fin m → R) (A : Matrix (Fin m) (Fin n) R) (s : Fin n → R) :
    dotProduct (r ᵥ* A) s = dotProduct r (A *ᵥ s) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Section 1: CKKS (ASIACRYPT 2017) Approximate Arithmetic FHE -/

/-- **CKKS Approximate Addition & Tensor-Multiplication Homomorphisms**:
    over ANY commutative ring `R`, if `c0 + c1 * s = m1 + e1` and `c0' + c1' * s = m2 + e2`,
    then ciphertext addition yields `(m1 + m2) + (e1 + e2)` and tensor multiplication yields
    `m1 * m2 + (m1 * e2 + m2 * e1 + e1 * e2)`. -/
theorem ckks_add_mul_approx {R : Type*} [CommRing R]
    (s c0 c1 c0' c1' m1 m2 e1 e2 : R)
    (h1 : c0 + c1 * s = m1 + e1) (h2 : c0' + c1' * s = m2 + e2) :
    (c0 + c0') + (c1 + c1') * s = (m1 + m2) + (e1 + e2) ∧
    (c0 * c0') + (c0 * c1' + c1 * c0') * s + (c1 * c1') * s ^ 2 =
      m1 * m2 + (m1 * e2 + m2 * e1 + e1 * e2) := by
  refine ⟨by linear_combination h1 + h2, ?_⟩
  have hprod : (c0 + c1 * s) * (c0' + c1' * s) = (m1 + e1) * (m2 + e2) := by rw [h1, h2]
  linear_combination hprod

/-- **CKKS Exact Rescaling Precision Bound (`|v / Δ + δ - Δ * m| ≤ |e| / Δ + |δ|`)**:
    for ANY scaling factor `Δ > 0`, message `m`, pre-rescaling noise `e`, and rounding error `δ`
    in `ℚ`, rescaling `v = Δ^2 * m + e` by `Δ` shrinks `e` by `1 / Δ` and bounds total error by
    `|e| / Δ + |δ|`! -/
theorem ckks_rescaling_error_bound (Δ m e δ : ℚ) (hΔ : 0 < Δ) :
    let v : ℚ := Δ ^ 2 * m + e
    |v / Δ + δ - Δ * m| ≤ |e| / Δ + |δ| := by
  intro v
  dsimp only [v]
  have hne : Δ ≠ 0 := ne_of_gt hΔ
  have hrew : (Δ ^ 2 * m + e) / Δ + δ - Δ * m = e / Δ + δ := by
    field_simp [hne]
    ring
  rw [hrew]
  calc |e / Δ + δ| ≤ |e / Δ| + |δ| := abs_add_le _ _
    _ = |e| / |Δ| + |δ| := by rw [abs_div]
    _ = |e| / Δ + |δ| := by rw [abs_of_pos hΔ]

/-- **CKKS Canonical Embedding Slot-Wise SIMD Homomorphism (mod `X^N + 1`)**:
    for ANY primitive `2N`-th roots `ζ : Fin k → F` (`(ζ j) ^ N = -1`), reducing a sum or
    product of polynomials modulo `X^N + 1` preserves exact slot-wise addition & multiplication
    at every slot `j : Fin k`! -/
theorem ckks_canonical_embedding_simd {F : Type*} [CommRing F] {k : ℕ}
    (N : ℕ) (ζ : Fin k → F) (hζ : ∀ j : Fin k, (ζ j) ^ N = -1)
    (P Q R_prod K : Polynomial F)
    (hmod : P * Q = R_prod + (X ^ N + 1) * K) (j : Fin k) :
    (P + Q).eval (ζ j) = P.eval (ζ j) + Q.eval (ζ j) ∧
    R_prod.eval (ζ j) = P.eval (ζ j) * Q.eval (ζ j) := by
  refine ⟨eval_add, ?_⟩
  have hev := congrArg (Polynomial.eval (ζ j)) hmod
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, hζ j, neg_add_cancel,
             zero_mul, add_zero] at hev
  exact hev.symm

/-! ### Section 2: Regev (STOC 2005) Plain-LWE Public-Key Encryption -/

/-- **Regev (STOC 2005) Exact LWE Decryption Decomposition**:
    given public key `(A, b = A *ᵥ s + e_pk)`, random subset vector `r : Fin m → R`, and
    ciphertext `(u, v) = (r ᵥ* A, dotProduct r b + m_scaled)`, decryption computes
    **`v - dotProduct u s = m_scaled + dotProduct r e_pk`**! -/
theorem regev_lwe_decrypt_exact {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (s : Fin n → R) (e_pk r : Fin m → R) (m_scaled : R) :
    let b : Fin m → R := A *ᵥ s + e_pk
    let u : Fin n → R := r ᵥ* A
    let v : R := dotProduct r b + m_scaled
    v - dotProduct u s = m_scaled + dotProduct r e_pk := by
  intro b u v
  dsimp only [b, u, v]
  rw [dotProduct_vecMul_eq, dotProduct_add]
  ring

/-- **Regev (2005) Exact Lossless Bit-Recovery Threshold (`2 * |e| < h`)**:
    encoding `false ↦ 0` and `true ↦ h` (`h > 0`), whenever noise `e : ℤ` satisfies `2 * |e| < h`,
    the noisy decryption `dec = (if bit then h else 0) + e` is strictly closer to `0` than to `h`
    when `bit = false`, and strictly closer to `h` than to `0` when `bit = true`! -/
theorem regev_bit_recovery_exact (h e : ℤ) (hh : 0 < h) (hnoise : 2 * |e| < h) (bit : Bool) :
    let dec : ℤ := (if bit then h else 0) + e
    (|dec| < |dec - h| ↔ bit = false) := by
  intro dec
  have hlo : -h < 2 * e := by
    have := neg_abs_le e
    omega
  have hhi : 2 * e < h := by
    have := le_abs_self e
    omega
  cases bit
  · dsimp only [dec]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, iff_true]
    have hneg : e - h < 0 := by omega
    rw [abs_of_neg hneg]
    have := le_abs_self e
    have := neg_abs_le e
    rw [abs_lt]
    omega
  · dsimp only [dec]
    simp only [↓reduceIte, Bool.true_eq_false, iff_false, not_lt]
    have hpos : 0 < h + e := by omega
    rw [add_sub_cancel_left, abs_of_pos hpos]
    have := le_abs_self e
    have := neg_abs_le e
    rw [abs_le]
    omega

/-! ### Section 3: Ajtai (STOC 1996) SIS Collision-Resistant Lattice Hash -/

/-- **Ajtai (STOC 1996) Collision → Short Integer Solution (SIS) Exact Reduction**:
    for ANY lattice matrix `A : Matrix (Fin n) (Fin m) ℤ`, modulus `q : ℤ`, norm bound `B : ℤ`,
    and ANY distinct inputs `x ≠ y` (`Fin m → ℤ`) with `∀ i, |x i| ≤ B`, `∀ i, |y i| ≤ B`,
    colliding modulo `q` (`∀ r, q ∣ (A *ᵥ x) r - (A *ᵥ y) r`):
    the difference `z = x - y` is **NONZERO** (`z ≠ 0`), lies in the modular SIS kernel
    **`∀ r, q ∣ (A *ᵥ z) r`**, and has bounded infinity norm **`∀ i, |z i| ≤ 2 * B`**! -/
theorem ajtai_collision_to_sis {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (q B : ℤ)
    (x y : Fin m → ℤ) (hne : x ≠ y)
    (hx : ∀ i : Fin m, |x i| ≤ B) (hy : ∀ i : Fin m, |y i| ≤ B)
    (hcoll : ∀ r : Fin n, q ∣ (A *ᵥ x) r - (A *ᵥ y) r) :
    let z : Fin m → ℤ := x - y
    z ≠ 0 ∧ (∀ r : Fin n, q ∣ (A *ᵥ z) r) ∧ (∀ i : Fin m, |z i| ≤ 2 * B) := by
  intro z
  refine ⟨sub_ne_zero.mpr hne, ?_, ?_⟩
  · intro r
    dsimp only [z]
    rw [Matrix.mulVec_sub]
    exact hcoll r
  · intro i
    dsimp only [z]
    simp only [Pi.sub_apply]
    calc |x i - y i| = |x i + (-y i)| := by rw [sub_eq_add_neg]
      _ ≤ |x i| + |-y i| := abs_add_le _ _
      _ = |x i| + |y i| := by rw [abs_neg]
      _ ≤ B + B := add_le_add (hx i) (hy i)
      _ = 2 * B := by ring

end CKKSRegevAjtai
