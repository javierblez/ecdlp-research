import Mathlib

/-!
# Asmuth-Bloom (1983) CRT Secret Sharing, Blakley (1979) Hyperplane Secret Sharing, &
# FrodoKEM (Plain-LWE) / SABER (Module-LWR) Post-Quantum Algebra in Lean 4 + Mathlib

Self-contained machine-checked formalization of two classical secret-sharing schemes and two
post-quantum lattice KEM foundations:

1. **Asmuth-Bloom (IEEE TIT 1983) CRT Threshold Secret Sharing**:
   - Threshold non-wraparound range condition (`asmuth_bloom_range_bound`): `s < p`, `α < A`,
     `p * A ≤ M_T` implies `s + α * p < M_T`.
   - Exact CRT reconstruction (`asmuth_bloom_reconstruct_exact`): any `y' < M_T` with
     `y' % M_T = (s + α * p) % M_T` recovers `y' = s + α * p` and `y' % p = s`.
   - Sub-threshold `(t - 1)` share invariance (`asmuth_bloom_subthreshold_shift`): shifting `y`
     by `k * M_bad` preserves every share `y % m_i` (`m_i ∣ M_bad`).

2. **Blakley (AFIPS 1979) Hyperplane-Intersection Secret Sharing**:
   - Exact unique hyperplane intersection recovery (`blakley_hyperplane_unique_recovery`):
     for invertible `A` (`A_inv * A = 1`), `A_inv *ᵥ (A *ᵥ x) = x` and `A *ᵥ x' = A *ᵥ x → x' = x`.
   - Exact `(t - 1)`-hyperplane perfect secrecy (`blakley_subthreshold_perfect_secrecy`):
     given any kernel direction `v` (`A_sub *ᵥ v = 0`, `v 0 ≠ 0`), EVERY candidate secret `s' ∈ F`
     admits a solution `x'` with identical shares `A_sub *ᵥ x' = A_sub *ᵥ x` and `x' 0 = s'`!

3. **FrodoKEM (Matrix-LWE) & SABER (Module-LWR Deterministic Rounding)**:
   - Exact FrodoKEM matrix-LWE decryption noise decomposition (`frodokem_matrix_lwe_noise_exact`):
     `V - U * S = M_enc + (S' * E - E' * S + E'')`.
   - Exact SABER LWR deterministic rounding bound (`saber_lwr_rounding_error_bound`):
     for rounding factor `d = 2 * h` (`h > 0`), `r = (x + h) / (2 * h)` satisfies
     **`-h < (2 * h) * r - x ∧ (2 * h) * r - x ≤ h`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace AsmuthBlakleySaber

open Matrix

/-! ### Section 1: Asmuth-Bloom (1983) CRT Threshold Secret Sharing -/

/-- **Asmuth-Bloom Threshold Range Bound**:
    if secret `s < p`, blinding multiplier `α < A`, and `t`-share modulus product `M_T ≥ p * A`,
    then the lifted integer `y = s + α * p` fits strictly below `M_T` (`y < M_T`). -/
theorem asmuth_bloom_range_bound (s p α A M_T : ℕ)
    (hs : s < p) (hα : α < A) (hM : p * A ≤ M_T) :
    s + α * p < M_T := by
  have h1 : (α + 1) * p ≤ A * p := Nat.mul_le_mul_right p hα
  have h2 : s + α * p < (α + 1) * p := by
    rw [add_mul, one_mul]
    omega
  rw [mul_comm] at hM
  omega

/-- **Asmuth-Bloom Exact CRT Reconstruction**:
    if `s < p`, `y = s + α * p < M_T`, and CRT recovery produces `y' < M_T` satisfying
    `y' % M_T = y % M_T`, then **`y' = y` and `y' % p = s`**! -/
theorem asmuth_bloom_reconstruct_exact (s p α M_T y' : ℕ)
    (hs : s < p) (hy : s + α * p < M_T) (hy' : y' < M_T)
    (hcrt : y' % M_T = (s + α * p) % M_T) :
    y' = s + α * p ∧ y' % p = s := by
  have heq : y' = s + α * p := by
    rw [← Nat.mod_eq_of_lt hy', hcrt, Nat.mod_eq_of_lt hy]
  refine ⟨heq, ?_⟩
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

/-- **Asmuth-Bloom Sub-Threshold Share Invariance**:
    if `m_i ∣ M_bad`, then shifting `y` by ANY multiple `k * M_bad` leaves party `i`'s CRT share
    unchanged: `(y + k * M_bad) % m_i = y % m_i`. -/
theorem asmuth_bloom_subthreshold_shift (y k m_i M_bad : ℕ) (hdvd : m_i ∣ M_bad) :
    (y + k * M_bad) % m_i = y % m_i := by
  rcases hdvd with ⟨q, rfl⟩
  have hmul : k * (m_i * q) = (k * q) * m_i := by ring
  rw [hmul, Nat.add_mul_mod_self_right]

/-! ### Section 2: Blakley (1979) Hyperplane-Intersection Secret Sharing -/

private lemma mulVec_mul_eq {F : Type*} [CommRing F] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) F) (B : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Blakley (1979) Exact Unique Hyperplane-Intersection Recovery**:
    given `t` linearly independent share hyperplanes `A *ᵥ x = b` (`A_inv * A = 1`),
    `A_inv *ᵥ (A *ᵥ x) = x`, and any `x'` satisfying `A *ᵥ x' = A *ᵥ x` equals `x`! -/
theorem blakley_hyperplane_unique_recovery {F : Type*} [CommRing F] {t : ℕ}
    (A A_inv : Matrix (Fin t) (Fin t) F) (hinv : A_inv * A = 1)
    (x x' : Fin t → F) :
    A_inv *ᵥ (A *ᵥ x) = x ∧ (A *ᵥ x' = A *ᵥ x → x' = x) := by
  have hrec : ∀ v : Fin t → F, A_inv *ᵥ (A *ᵥ v) = v := fun v => by
    rw [← mulVec_mul_eq, hinv, Matrix.one_mulVec]
  refine ⟨hrec x, fun heq => ?_⟩
  rw [← hrec x', heq, hrec x]

/-- **Blakley `(t - 1)`-Hyperplane Perfect Secrecy**:
    given `r` share hyperplanes `A_sub *ᵥ x = b` admitting a kernel vector `v` (`A_sub *ᵥ v = 0`)
    with `v i0 ≠ 0` at the secret coordinate `i0`, for EVERY candidate secret `s' : F`, there
    exists `x' : Fin t → F` matching ALL `r` shares (`A_sub *ᵥ x' = A_sub *ᵥ x`) with `x' i0 = s'`! -/
theorem blakley_subthreshold_perfect_secrecy {F : Type*} [Field F] {r t : ℕ}
    (A_sub : Matrix (Fin r) (Fin t) F) (x v : Fin t → F) (i0 : Fin t)
    (hker : A_sub *ᵥ v = 0) (hv0 : v i0 ≠ 0) (s' : F) :
    let lam : F := (s' - x i0) / v i0
    let x' : Fin t → F := x + lam • v
    A_sub *ᵥ x' = A_sub *ᵥ x ∧ x' i0 = s' := by
  intro lam x'
  constructor
  · dsimp only [x']
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hker, smul_zero, add_zero]
  · dsimp only [x', lam]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hv0]
    ring

/-! ### Section 3: FrodoKEM (Matrix-LWE) & SABER (Module-LWR Deterministic Rounding) -/

/-- **FrodoKEM Exact Matrix-LWE Decryption Noise Decomposition**:
    over ANY commutative ring `R`, with public matrix `B = A * S + E`, ciphertext
    `U = S' * A + E'`, and `V = S' * B + E'' + M_enc`, decryption computes
    **`V - U * S = M_enc + (S' * E - E' * S + E'')`**! -/
theorem frodokem_matrix_lwe_noise_exact {R : Type*} [CommRing R] {m n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R)
    (S E : Matrix (Fin n) (Fin k) R)
    (S' E' : Matrix (Fin m) (Fin n) R)
    (E'' M_enc : Matrix (Fin m) (Fin k) R) :
    let B := A * S + E
    let U := S' * A + E'
    let V := S' * B + E'' + M_enc
    V - U * S = M_enc + (S' * E - E' * S + E'') := by
  intro B U V
  dsimp only [B, U, V]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

/-- **SABER Module-LWR Exact Deterministic Rounding Error Bound (`-h < 2*h*r - x ≤ h`)**:
    for ANY rounding modulus ratio `d = 2 * h` (`h > 0`, modeling `2^(ε_q - ε_p)`) and ANY
    integer `x : ℤ`, rounding `r = (x + h) / (2 * h)` incurs exact rounding error
    `err = (2 * h) * r - x` strictly bounded by **`-h < err ∧ err ≤ h`**! -/
theorem saber_lwr_rounding_error_bound (h x : ℤ) (hh : 0 < h) :
    let r : ℤ := (x + h) / (2 * h)
    let err : ℤ := (2 * h) * r - x
    ((-h) < err ∧ err ≤ h) := by
  intro r err
  have h2h : 0 < 2 * h := by omega
  have hdiv : (2 * h) * ((x + h) / (2 * h)) + (x + h) % (2 * h) = x + h :=
    Int.mul_ediv_add_emod (x + h) (2 * h)
  have hrem_lo : 0 ≤ (x + h) % (2 * h) := Int.emod_nonneg (x + h) (by omega)
  have hrem_hi : (x + h) % (2 * h) < 2 * h := Int.emod_lt_of_pos (x + h) h2h
  dsimp only [err, r]
  omega

end AsmuthBlakleySaber
