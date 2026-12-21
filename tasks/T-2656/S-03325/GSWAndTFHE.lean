import Mathlib

/-!
# GSW (CRYPTO 2013) Approximate-Eigenvector FHE & TFHE (ASIACRYPT 2016)
# External Product `⊡`, CMux Gate, & Negacyclic Blind Rotation in Lean 4 + Mathlib

Self-contained machine-checked formalization of third-generation Fully Homomorphic Encryption
(GSW & TFHE) over arbitrary commutative rings `R`:

1. **GSW (Gentry-Sahai-Waters, CRYPTO 2013) Approximate-Eigenvector FHE**:
   - **Homomorphic Addition (`gsw_homomorphic_add`)**:
     `(C1 + C2) *ᵥ v = (μ1 + μ2) • (G *ᵥ v) + (e1 + e2)`.
   - **Asymmetric-Noise Homomorphic Multiplication (`gsw_homomorphic_mul_asymmetric`)**:
     given gadget decomposition `Ginv C1 * G = C1`, the product `C_mul = Ginv C1 * C2` satisfies
     **`(Ginv C1 * C2) *ᵥ v = (μ2 * μ1) • (G *ᵥ v) + (μ2 • e1 + Ginv C1 *ᵥ e2)`**
     (proving `e1` is scaled ONLY by the plaintext scalar `μ2 ∈ {0, 1}`, explaining GSW's
     asymmetric linear depth-noise growth!).
   - **Universal GSW Homomorphic NAND Gate (`gsw_nand_gate_exact`)**:
     `C_NAND = G - Ginv C1 * C2` encrypts `1 - μ2 * μ1` with exact noise `-(μ2 • e1 + Ginv C1 *ᵥ e2)`.

2. **TFHE (Chillotti-Gama-Georgieva-Izabachène, ASIACRYPT 2016)**:
   - **TFHE External Product `RLWE ⊡ RGSW` (`tfhe_external_product_exact`)**:
     for RLWE ciphertext `c` (`dotProduct c s = m_c + e_c`), RGSW ciphertext `C`
     (`C *ᵥ s = μ • (G *ᵥ s) + e_C`), and gadget decomposition `g_inv c` (`g_inv c ᵥ* G = c`),
     **`dotProduct (g_inv c ᵥ* C) s = μ * m_c + (μ * e_c + dotProduct (g_inv c) e_C)`**!
   - **TFHE Homomorphic `CMux` Selector (`tfhe_cmux_exact`)**:
     `cmux = d0 + ((d1 - d0) ⊡ C_b)` selects `m0` when `b = false` and `m1` when `b = true`!
   - **TFHE Blind Rotation Negacyclic Anti-Periodicity (`tfhe_blind_rotation_antiperiodic`)**:
     at any `2N`-th root `ω` with `ω ^ N = -1`, shifting a test polynomial `T(X)` by `X^(a + N)`
     negates its evaluation: `eval ω (X^(a + N) * T) = - eval ω (X^a * T)`.

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace GSWTFHE

open Matrix Polynomial

private lemma mulVec_mul_eq {R : Type*} [CommRing R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma dotProduct_vecMul_eq {R : Type*} [CommRing R] {m n : ℕ}
    (u : Fin m → R) (A : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    dotProduct (u ᵥ* A) v = dotProduct u (A *ᵥ v) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Section 1: GSW (CRYPTO 2013) Approximate-Eigenvector FHE -/

/-- **GSW Homomorphic Addition**:
    adding two approximate-eigenvector ciphertexts `C1, C2` adds eigenvalues and noise vectors linearly. -/
theorem gsw_homomorphic_add {R : Type*} [CommRing R] {N n : ℕ}
    (G C1 C2 : Matrix (Fin N) (Fin n) R) (v : Fin n → R)
    (μ1 μ2 : R) (e1 e2 : Fin N → R)
    (hC1 : C1 *ᵥ v = μ1 • (G *ᵥ v) + e1)
    (hC2 : C2 *ᵥ v = μ2 • (G *ᵥ v) + e2) :
    (C1 + C2) *ᵥ v = (μ1 + μ2) • (G *ᵥ v) + (e1 + e2) := by
  rw [Matrix.add_mulVec, hC1, hC2, add_smul]
  funext i
  simp only [Pi.add_apply]
  ring

/-- **GSW (CRYPTO 2013) Asymmetric-Noise Homomorphic Multiplication**:
    given gadget-decomposed `D1 : Matrix (Fin N) (Fin N) R` satisfying `D1 * G = C1`,
    forming `C_mul = D1 * C2` yields eigenvalue `μ2 * μ1` with asymmetric noise
    `μ2 • e1 + D1 *ᵥ e2` (scaling `e1` ONLY by the plaintext scalar `μ2`!). -/
theorem gsw_homomorphic_mul_asymmetric {R : Type*} [CommRing R] {N n : ℕ}
    (G C1 C2 : Matrix (Fin N) (Fin n) R)
    (D1 : Matrix (Fin N) (Fin N) R) (hGinv : D1 * G = C1)
    (v : Fin n → R) (μ1 μ2 : R) (e1 e2 : Fin N → R)
    (hC1 : C1 *ᵥ v = μ1 • (G *ᵥ v) + e1)
    (hC2 : C2 *ᵥ v = μ2 • (G *ᵥ v) + e2) :
    (D1 * C2) *ᵥ v = (μ2 * μ1) • (G *ᵥ v) + (μ2 • e1 + D1 *ᵥ e2) := by
  rw [mulVec_mul_eq, hC2, Matrix.mulVec_add, Matrix.mulVec_smul,
      ← mulVec_mul_eq, hGinv, hC1, smul_add, smul_smul]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  ring

/-- **Universal GSW Homomorphic NAND Gate**:
    `C_NAND = G - D1 * C2` encrypts `1 - μ2 * μ1` (`= NAND(μ1, μ2)` for `μ1, μ2 ∈ {0, 1}`)
    with exact negated asymmetric noise `-(μ2 • e1 + D1 *ᵥ e2)`! -/
theorem gsw_nand_gate_exact {R : Type*} [CommRing R] {N n : ℕ}
    (G C1 C2 : Matrix (Fin N) (Fin n) R)
    (D1 : Matrix (Fin N) (Fin N) R) (hGinv : D1 * G = C1)
    (v : Fin n → R) (μ1 μ2 : R) (e1 e2 : Fin N → R)
    (hC1 : C1 *ᵥ v = μ1 • (G *ᵥ v) + e1)
    (hC2 : C2 *ᵥ v = μ2 • (G *ᵥ v) + e2) :
    (G - D1 * C2) *ᵥ v = (1 - μ2 * μ1) • (G *ᵥ v) + (-(μ2 • e1 + D1 *ᵥ e2)) := by
  rw [Matrix.sub_mulVec, gsw_homomorphic_mul_asymmetric G C1 C2 D1 hGinv v μ1 μ2 e1 e2 hC1 hC2]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Section 2: TFHE (ASIACRYPT 2016) External Product, CMux, & Blind Rotation -/

/-- **TFHE External Product `RLWE ⊡ RGSW` Exact Decryption Equation**:
    for an RLWE ciphertext `c : Fin n → R` (`dotProduct c s = m_c + e_c`), an RGSW ciphertext
    `C : Matrix (Fin N) (Fin n) R` (`C *ᵥ s = μ • (G *ᵥ s) + e_C`), and gadget decomposition
    `u : Fin N → R` satisfying `u ᵥ* G = c`, the external product `c_out = u ᵥ* C` satisfies
    **`dotProduct c_out s = μ * m_c + (μ * e_c + dotProduct u e_C)`**! -/
theorem tfhe_external_product_exact {R : Type*} [CommRing R] {N n : ℕ}
    (G C : Matrix (Fin N) (Fin n) R) (c s : Fin n → R) (u : Fin N → R)
    (hg : u ᵥ* G = c)
    (m_c e_c μ : R) (e_C : Fin N → R)
    (hc : dotProduct c s = m_c + e_c)
    (hC : C *ᵥ s = μ • (G *ᵥ s) + e_C) :
    dotProduct (u ᵥ* C) s = μ * m_c + (μ * e_c + dotProduct u e_C) := by
  rw [dotProduct_vecMul_eq, hC, dotProduct_add, dotProduct_smul,
      ← dotProduct_vecMul_eq, hg, hc, smul_eq_mul]
  ring

/-- **TFHE Homomorphic `CMux(C_b, d0, d1) = d0 + (d1 - d0) ⊡ C_b` Exact Selection**:
    with selector bit `b : Bool` (`μ = if b then 1 else 0`), `CMux` decrypts to `m0` when
    `b = false` and `m1` when `b = true`, with exact additive noise! -/
theorem tfhe_cmux_exact {R : Type*} [CommRing R] {N n : ℕ}
    (G C_b : Matrix (Fin N) (Fin n) R) (d0 d1 s : Fin n → R) (u : Fin N → R)
    (hg : u ᵥ* G = d1 - d0)
    (m0 e0 m1 e1 : R) (e_C : Fin N → R) (b : Bool)
    (hd0 : dotProduct d0 s = m0 + e0)
    (hd1 : dotProduct d1 s = m1 + e1)
    (hCb : C_b *ᵥ s = (if b then (1 : R) else 0) • (G *ᵥ s) + e_C) :
    let cmux : Fin n → R := d0 + (u ᵥ* C_b)
    dotProduct cmux s =
      (if b then m1 else m0) + ((if b then e1 else e0) + dotProduct u e_C) := by
  intro cmux
  have hdiff : dotProduct (d1 - d0) s = (m1 - m0) + (e1 - e0) := by
    rw [sub_dotProduct, hd1, hd0]; ring
  have hext := tfhe_external_product_exact G C_b (d1 - d0) s u hg
    (m1 - m0) (e1 - e0) (if b then (1 : R) else 0) e_C hdiff hCb
  dsimp only [cmux]
  rw [add_dotProduct, hd0, hext]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- **TFHE Blind Rotation Negacyclic Anti-Periodicity (`X^(a + N) ≡ -X^a mod (X^N + 1)`)**:
    for ANY `2N`-th negacyclic root `ω` (`ω ^ N = -1`) in a commutative ring `F`, rotating a
    test polynomial `T : Polynomial F` by `a + N` negates its evaluation at `ω`:
    `eval ω (X ^ (a + N) * T) = - eval ω (X ^ a * T)`! -/
theorem tfhe_blind_rotation_antiperiodic {F : Type*} [CommRing F] (N a : ℕ) (ω : F)
    (hω : ω ^ N = -1) (T : Polynomial F) :
    (X ^ (a + N) * T).eval ω = - (X ^ a * T).eval ω := by
  simp only [eval_mul, eval_pow, eval_X, pow_add, hω]
  ring

end GSWTFHE
