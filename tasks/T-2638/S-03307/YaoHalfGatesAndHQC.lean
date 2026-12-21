import Mathlib

/-!
# Yao's Garbled Circuits (1986) Free-XOR (2008) & Half-Gates (EUROCRYPT 2015) +
# HQC (Hamming Quasi-Cyclic, NIST PQC 2025) Code-Based KEM in Lean 4 + Mathlib

Self-contained machine-checked formalization of two cornerstone cryptographic constructions:

1. **Yao's Garbled Circuits — Free-XOR (Kolesnikov-Schneider 2008) & Half-Gates
   (Zahur-Rosulek-Evans, EUROCRYPT 2015)** over ANY characteristic-2 ring `R` (`∀ x, x + x = 0`,
   modeling `λ`-bit wire labels `GF(2)^λ` with global offset `Δ : R`):
   - **Free-XOR Gate (`freexor_gate_exact`)**: `W_a(a) + W_b(b) = (A0 + B0) + (a ⊕ b) * Δ`
     with zero ciphertexts and zero hash evaluations.
   - **Half-Gates Algebraic Decomposition (`halfgates_and_decomp_exact`)**:
     `a ∧ b = (a ∧ r) ⊕ (a ∧ (b ⊕ r))`.
   - **Generator Half-Gate (`halfgates_generator_exact`)**: 1-ciphertext garbling of `a ∧ r`.
   - **Evaluator Half-Gate (`halfgates_evaluator_exact`)**: 1-ciphertext garbling of `a ∧ b_pub`.
   - **Full 2-Ciphertext Half-Gates AND (`halfgates_full_and_exact`)**: combining generator and
     evaluator half-gates via Free-XOR yields `W_G + W_E = (H A0 + H B0) + (a ∧ b) * Δ` for ALL
     `a, b, r : Bool`!

2. **HQC (Hamming Quasi-Cyclic, NIST PQC 2025 Standardized Code-Based KEM)**:
   - **Exact HQC Decryption Noise Decomposition (`hqc_decrypt_noise_exact`)**: over ANY
     commutative ring `R` (modeling `GF(2)[X] / (X^n - 1)`), with public key `s = x + h * y` and
     ciphertext `(u, v) = (r1 + h * r2, mCode + s * r2 + e)`, `v - u * y = mCode + (x * r2 - r1 * y + e)`
     (and in characteristic 2, `v + u * y = mCode + x * r2 + r1 * y + e`).
   - **Quasi-Cyclic Circulant Convolution Homomorphism (`circulant_mul_eval_exact`)**:
     reducing `P * Q` modulo `X^n - 1` preserves evaluation at every `n`-th root of unity `ω`.
   - **Hamming Weight Triangle Inequality & Negation Invariance (`hammingWeight_triangle`,
     `hammingWeight_neg`)** on `Fin n → R`.
   - **Unique Bounded-Distance Decoding (`hqc_bounded_distance_unique_decode`)**: for any code
     of minimum Hamming distance `> 2 * t`, any noise vector with `hw(err) ≤ t` decodes uniquely
     to the transmitted codeword `c`.

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace YaoHalfGatesHQC

open Polynomial

/-! ### Section 1: Yao Garbled Circuits — Free-XOR & Half-Gates (2 Ciphertexts / AND) -/

/-- Free-XOR wire label encoding: `W_0` for `false`, `W_0 + Δ` for `true`. -/
def wireLabel {R : Type*} [CommRing R] (W0 Δ : R) (b : Bool) : R :=
  W0 + if b then Δ else 0

/-- **Kolesnikov-Schneider (2008) Free-XOR Gate Exactness**:
    over any characteristic-2 ring `R` (`∀ x, x + x = 0`), adding two wire labels with the same
    global offset `Δ` produces the exact wire label for `xor a b` with zero-label `A0 + B0`. -/
theorem freexor_gate_exact {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0) (A0 B0 Δ : R) (a b : Bool) :
    wireLabel A0 Δ a + wireLabel B0 Δ b = wireLabel (A0 + B0) Δ (xor a b) := by
  cases a <;> cases b
  · change wireLabel A0 Δ false + wireLabel B0 Δ false = wireLabel (A0 + B0) Δ false
    unfold wireLabel
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · change wireLabel A0 Δ false + wireLabel B0 Δ true = wireLabel (A0 + B0) Δ true
    unfold wireLabel
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · change wireLabel A0 Δ true + wireLabel B0 Δ false = wireLabel (A0 + B0) Δ true
    unfold wireLabel
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · change wireLabel A0 Δ true + wireLabel B0 Δ true = wireLabel (A0 + B0) Δ false
    unfold wireLabel
    simp only [Bool.false_eq_true, ↓reduceIte]
    calc A0 + Δ + (B0 + Δ) = A0 + B0 + (Δ + Δ) := by ring
      _ = A0 + B0 + 0 := by rw [hchar2 Δ]

/-- **Zahur-Rosulek-Evans (EUROCRYPT 2015) Half-Gates Boolean Identity**:
    for all bits `a, b, r : Bool`, `a && b = xor (a && r) (a && xor b r)`. -/
theorem halfgates_and_decomp_exact (a b r : Bool) :
    (a && b) = xor (a && r) (a && xor b r) := by
  cases a <;> cases b <;> cases r <;> decide

/-- **Generator Half-Gate (1 Ciphertext) Exactness**:
    given hash `H : R → R`, zero-label `A0`, secret generator bit `r`, and single ciphertext
    `T_G = H A0 + H (A0 + Δ) + (if r then Δ else 0)`, evaluator's output
    `W_G = H (wireLabel A0 Δ a) + (if a then T_G else 0)` equals `wireLabel (H A0) Δ (a && r)`. -/
theorem halfgates_generator_exact {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0) (H : R → R) (A0 Δ : R) (a r : Bool) :
    let T_G : R := H A0 + H (A0 + Δ) + if r then Δ else 0
    H (wireLabel A0 Δ a) + (if a then T_G else 0) = wireLabel (H A0) Δ (a && r) := by
  intro T_G
  dsimp only [T_G]
  cases a
  · change H (wireLabel A0 Δ false) + (if false then _ else 0) = wireLabel (H A0) Δ false
    unfold wireLabel
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  · change H (wireLabel A0 Δ true) + (if true then _ else 0) = wireLabel (H A0) Δ r
    unfold wireLabel
    simp only [↓reduceIte]
    calc H (A0 + Δ) + (H A0 + H (A0 + Δ) + if r then Δ else 0)
        = (H (A0 + Δ) + H (A0 + Δ)) + (H A0 + if r then Δ else 0) := by ring
      _ = H A0 + if r then Δ else 0 := by rw [hchar2, zero_add]

/-- **Evaluator Half-Gate (1 Ciphertext) Exactness**:
    given hash `H : R → R`, wire zero-labels `A0, B0`, known masked bit `b_pub`, and single
    ciphertext `T_E = H B0 + H (B0 + Δ) + A0`, evaluator's output
    `W_E = H (wireLabel B0 Δ b_pub) + (if b_pub then T_E + wireLabel A0 Δ a else 0)` equals
    `wireLabel (H B0) Δ (a && b_pub)`. -/
theorem halfgates_evaluator_exact {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0) (H : R → R) (A0 B0 Δ : R) (a b_pub : Bool) :
    let T_E : R := H B0 + H (B0 + Δ) + A0
    H (wireLabel B0 Δ b_pub) + (if b_pub then T_E + wireLabel A0 Δ a else 0) =
      wireLabel (H B0) Δ (a && b_pub) := by
  intro T_E
  dsimp only [T_E]
  cases b_pub
  · have ha : (a && false) = false := Bool.and_false a
    rw [ha]
    unfold wireLabel
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  · have ha : (a && true) = a := Bool.and_true a
    rw [ha]
    unfold wireLabel
    simp only [↓reduceIte]
    calc H (B0 + Δ) + (H B0 + H (B0 + Δ) + A0 + (A0 + if a then Δ else 0))
        = (H (B0 + Δ) + H (B0 + Δ)) + (A0 + A0) + (H B0 + if a then Δ else 0) := by ring
      _ = H B0 + if a then Δ else 0 := by rw [hchar2, hchar2, zero_add, zero_add]

/-- **Full 2-Ciphertext Half-Gates AND Garbling Exactness (EUROCRYPT 2015)**:
    combining the generator half-gate `W_G` (1 ciphertext `T_G`) and evaluator half-gate `W_E`
    (1 ciphertext `T_E`) with masked wire bit `b_pub = xor b r` via Free-XOR yields the EXACT
    garbled AND wire label `wireLabel (H A0 + H B0) Δ (a && b)` for ALL `a, b, r : Bool`. -/
theorem halfgates_full_and_exact {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0) (H : R → R) (A0 B0 Δ : R) (a b r : Bool) :
    let T_G : R := H A0 + H (A0 + Δ) + if r then Δ else 0
    let T_E : R := H B0 + H (B0 + Δ) + A0
    let b_pub : Bool := xor b r
    let W_G : R := H (wireLabel A0 Δ a) + (if a then T_G else 0)
    let W_E : R := H (wireLabel B0 Δ b_pub) + (if b_pub then T_E + wireLabel A0 Δ a else 0)
    W_G + W_E = wireLabel (H A0 + H B0) Δ (a && b) := by
  intro T_G T_E b_pub W_G W_E
  have hG : W_G = wireLabel (H A0) Δ (a && r) := halfgates_generator_exact hchar2 H A0 Δ a r
  have hE : W_E = wireLabel (H B0) Δ (a && b_pub) := halfgates_evaluator_exact hchar2 H A0 B0 Δ a b_pub
  rw [hG, hE, freexor_gate_exact hchar2 (H A0) (H B0) Δ (a && r) (a && b_pub),
      ← halfgates_and_decomp_exact a b r]

/-! ### Section 2: HQC (Hamming Quasi-Cyclic, NIST PQC 2025) Code-Based KEM -/

/-- **HQC Exact Decryption Noise Decomposition**:
    in ANY commutative ring `R` (modeling `GF(2)[X] / (X^n - 1)`), with public key
    `s = x + h * y` and ciphertext `(u, v) = (r1 + h * r2, mCode + s * r2 + e)`:
    1. `v - u * y = mCode + (x * r2 - r1 * y + e)` over any `CommRing R`, and
    2. in characteristic 2 (`∀ a, a + a = 0`), `v + u * y = mCode + (x * r2 + r1 * y + e)`. -/
theorem hqc_decrypt_noise_exact {R : Type*} [CommRing R]
    (h x y r1 r2 e mCode : R) :
    let s : R := x + h * y
    let u : R := r1 + h * r2
    let v : R := mCode + s * r2 + e
    v - u * y = mCode + (x * r2 - r1 * y + e) ∧
    ((∀ a : R, a + a = 0) → v + u * y = mCode + (x * r2 + r1 * y + e)) := by
  intro s u v
  constructor
  · dsimp only [s, u, v]; ring
  · intro hchar2
    dsimp only [s, u, v]
    calc mCode + (x + h * y) * r2 + e + (r1 + h * r2) * y
        = (h * y * r2 + h * y * r2) + (mCode + (x * r2 + r1 * y + e)) := by ring
      _ = mCode + (x * r2 + r1 * y + e) := by rw [hchar2, zero_add]

/-- **Quasi-Cyclic Circulant Convolution Homomorphism (`mod X^n - 1`)**:
    if `ω ^ n = 1` and `P * Q = R_rem + (X ^ n - 1) * K` in `Polynomial F`, then
    `R_rem.eval ω = P.eval ω * Q.eval ω`. -/
theorem circulant_mul_eval_exact {F : Type*} [CommRing F] (n : ℕ) (ω : F)
    (hω : ω ^ n = 1) (P Q R_rem K : Polynomial F)
    (hmod : P * Q = R_rem + (X ^ n - 1) * K) :
    R_rem.eval ω = P.eval ω * Q.eval ω := by
  have hev := congrArg (Polynomial.eval ω) hmod
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one, hω, sub_self,
             zero_mul, add_zero] at hev
  exact hev.symm

/-- Hamming weight of a length-`n` vector `v : Fin n → R`. -/
def hammingWeight {R : Type*} [Zero R] [DecidableEq R] {n : ℕ} (v : Fin n → R) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card

/-- **Hamming Weight Negation Invariance**: `hammingWeight (-a) = hammingWeight a`. -/
theorem hammingWeight_neg {R : Type*} [AddGroup R] [DecidableEq R] {n : ℕ} (a : Fin n → R) :
    hammingWeight (-a) = hammingWeight a := by
  unfold hammingWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_ne_zero]

/-- **Hamming Weight Triangle Inequality**: `hammingWeight (a + b) ≤ hammingWeight a + hammingWeight b`. -/
theorem hammingWeight_triangle {R : Type*} [AddGroup R] [DecidableEq R] {n : ℕ}
    (a b : Fin n → R) :
    hammingWeight (a + b) ≤ hammingWeight a + hammingWeight b := by
  unfold hammingWeight
  have hsub : Finset.univ.filter (fun i : Fin n => (a + b) i ≠ 0) ⊆
      Finset.univ.filter (fun i : Fin n => a i ≠ 0) ∪
      Finset.univ.filter (fun i : Fin n => b i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
    by_contra hboth
    push_neg at hboth
    rw [hboth.1, hboth.2, add_zero] at hi
    exact hi rfl
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- **HQC Unique Bounded-Distance Decoding Theorem**:
    if a code `C` has minimum Hamming distance `> 2 * t` (i.e. `c1 ≠ c2 → 2 * t < hw(c1 - c2)`)
    and noise `err` has `hw(err) ≤ t`, then for every codeword `c ∈ C`, NO distinct codeword
    `c' ∈ C` (`c' ≠ c`) lies within Hamming distance `t` of the noisy codeword `c + err`. -/
theorem hqc_bounded_distance_unique_decode {R : Type*} [AddCommGroup R] [DecidableEq R] {n : ℕ}
    (C : Set (Fin n → R)) (t : ℕ)
    (hdmin : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → 2 * t < hammingWeight (c1 - c2))
    (c c' err : Fin n → R) (hc : c ∈ C) (hc' : c' ∈ C) (hne : c ≠ c')
    (herr : hammingWeight err ≤ t) :
    t < hammingWeight ((c + err) - c') := by
  by_contra hle
  push_neg at hle
  have hsplit : c - c' = ((c + err) - c') + (-err) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    abel
  have htri : hammingWeight (c - c') ≤ hammingWeight ((c + err) - c') + hammingWeight err := by
    rw [hsplit, ← hammingWeight_neg err]
    exact hammingWeight_triangle ((c + err) - c') (-err)
  have hd := hdmin c hc c' hc' hne
  omega

end YaoHalfGatesHQC
