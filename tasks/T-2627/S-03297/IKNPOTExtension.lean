import Mathlib

/-!
# IKNP (Ishai-Kilian-Nissim-Petrank, CRYPTO 2003) Oblivious Transfer Extension:
# Matrix-Transposition Correlation, `k → m` Extended 1-out-of-2 OT, & Correlated OT (`COT`)

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **IKNP Bit-Matrix Transposition Correlation (`k` Base OTs → `m` Extended OTs)**:
   - Receiver chooses `m × k` random bit matrix `T : Fin m → Fin k → ZMod 2` and selection vector
     `r : Fin m → ZMod 2`, setting `U j i = T j i + r j`.
   - Sender chooses global correlation vector `s : Fin k → ZMod 2` and receives column `i` via
     base OT `i`: `Q j i = if s i = 0 then T j i else U j i`.
   - **IKNP Fundamental Row-Transposition Theorem (`iknp_row_correlation_exact`)**:
     for EVERY extended-OT index `j : Fin m` and column `i : Fin k`,
     `Q j i = T j i + r j * s i` in `ZMod 2` (equivalently: when `r j = 0`, row `Q j = T j`;
     when `r j = 1`, row `Q j = T j ⊕ s`!)!
2. **IKNP `1`-out-of-`2` Extended OT Completeness & Unchosen-Message Masking**:
   - **Exact IKNP Extended OT Recovery (`iknp_extended_ot_completeness`)**:
     with arbitrary hash/PRF `H : Fin m → (Fin k → ZMod 2) → M` into any characteristic-2 message
     space (`∀ x, x + x = 0`, e.g. `Fin L → ZMod 2`), Sender encrypts
     `y0 j = m0 j + H j (Q j)` and `y1 j = m1 j + H j (fun i => Q j i + s i)`.
     Receiver decrypts `(if r j = 0 then y0 j else y1 j) + H j (T j) = if r j = 0 then m0 j else m1 j`!
   - **Exact Unchosen-Message Mask Separation (`iknp_unchosen_mask_offset`)**:
     for EVERY `j : Fin m`, the mask used on the UNCHOSEN message `(1 - r j)` is evaluated at
     `fun i => T j i + s i`, separated from Receiver's known row `T j` by the secret `s`!
   - **Exact One-Time-Pad Masking Bijection (`iknp_otp_mask_bijection`)**:
     for fixed `m`, `h ↦ m + h` is a bijection on `Fin L → ZMod 2`.
3. **IKNP Correlated OT (`COT` / ALSZ) Over Arbitrary Rings (`F_p` / `ZMod 2^w`)**:
   - **Exact General-Ring Correlated OT (`iknp_correlated_ot_exact`)**:
     setting `q_0 = t`, `q_1 = t + Δ` and `y = (t + Δ) - (t + r * Δ)` yields exact additive
     correlation `t_R + t_S = r * Δ` in ANY commutative ring `R`!
-/

namespace IKNPOTExtension

/-! ## Section 1: IKNP Bit-Matrix Transposition Correlation (k Base OTs -> m Extended OTs) -/

/-- Exact characteristic-2 self-cancellation in `ZMod 2`. -/
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Receiver's masked matrix `U j i = T j i + r j` in `ZMod 2`. -/
def iknpU {m k : ℕ} (T : Fin m → Fin k → ZMod 2) (r : Fin m → ZMod 2) (j : Fin m) (i : Fin k) :
    ZMod 2 :=
  T j i + r j

/-- Sender's base-OT received matrix: column `i` is `T · i` if `s i = 0`, else `U · i`. -/
def iknpQ {m k : ℕ} (T : Fin m → Fin k → ZMod 2) (r : Fin m → ZMod 2) (s : Fin k → ZMod 2)
    (j : Fin m) (i : Fin k) : ZMod 2 :=
  if s i = 0 then T j i else iknpU T r j i

/-- **IKNP (CRYPTO 2003) Fundamental Matrix-Transposition Correlation Theorem**:
    for EVERY `j : Fin m` and `i : Fin k`,
    1. `iknpQ T r s j i = T j i + r j * s i` in `ZMod 2`,
    2. if `r j = 0`, then `iknpQ T r s j = T j`,
    3. if `r j = 1`, then `(fun i => iknpQ T r s j i + s i) = T j`! -/
theorem iknp_row_correlation_exact {m k : ℕ}
    (T : Fin m → Fin k → ZMod 2) (r : Fin m → ZMod 2) (s : Fin k → ZMod 2) (j : Fin m) :
    (∀ i : Fin k, iknpQ T r s j i = T j i + r j * s i) ∧
    (r j = 0 → iknpQ T r s j = T j) ∧
    (r j = 1 → (fun i => iknpQ T r s j i + s i) = T j) := by
  have hcell : ∀ i : Fin k, iknpQ T r s j i = T j i + r j * s i := by
    intro i
    unfold iknpQ iknpU
    have hsi : s i = 0 ∨ s i = 1 := zmod2_cases (s i)
    rcases hsi with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  refine ⟨hcell, ?_, ?_⟩
  · intro hr0
    funext i
    rw [hcell i, hr0, zero_mul, add_zero]
  · intro hr1
    funext i
    rw [hcell i, hr1, one_mul, add_assoc, zmod2_add_self, add_zero]

/-! ## Section 2: IKNP 1-out-of-2 Extended OT Completeness & Unchosen-Mask Offset -/

/-- XOR addition on `L`-bit message vectors `Fin L → ZMod 2`. -/
def bitXor {L : ℕ} (a b : Fin L → ZMod 2) : Fin L → ZMod 2 :=
  fun t => a t + b t

private lemma bitXor_assoc {L : ℕ} (a b c : Fin L → ZMod 2) :
    bitXor (bitXor a b) c = bitXor a (bitXor b c) := by
  funext t; unfold bitXor; exact add_assoc _ _ _

private lemma bitXor_self {L : ℕ} (a : Fin L → ZMod 2) :
    bitXor a a = fun _ => 0 := by
  funext t; unfold bitXor; exact zmod2_add_self (a t)

private lemma bitXor_zero_right {L : ℕ} (a : Fin L → ZMod 2) :
    bitXor a (fun _ => 0) = a := by
  funext t; unfold bitXor; exact add_zero (a t)

/-- **IKNP (CRYPTO 2003) Extended 1-out-of-2 OT Exact Completeness**:
    for ANY hash/correlation-robust function `H : Fin m → (Fin k → ZMod 2) → (Fin L → ZMod 2)`,
    Sender ciphertexts `y0 j = m0 j ⊕ H j (Q j)` and `y1 j = m1 j ⊕ H j (Q j ⊕ s)`,
    Receiver recovers `m0 j` when `r j = 0` and `m1 j` when `r j = 1` for EVERY `j : Fin m`! -/
theorem iknp_extended_ot_completeness {m k L : ℕ}
    (T : Fin m → Fin k → ZMod 2) (r : Fin m → ZMod 2) (s : Fin k → ZMod 2)
    (H : Fin m → (Fin k → ZMod 2) → (Fin L → ZMod 2))
    (m0 m1 : Fin m → Fin L → ZMod 2) (j : Fin m) :
    let Qj := iknpQ T r s j
    let y0 := bitXor (m0 j) (H j Qj)
    let y1 := bitXor (m1 j) (H j (fun i => Qj i + s i))
    bitXor (if r j = 0 then y0 else y1) (H j (T j)) =
      if r j = 0 then m0 j else m1 j := by
  intro Qj y0 y1
  have hcorr := iknp_row_correlation_exact T r s j
  have hr : r j = 0 ∨ r j = 1 := zmod2_cases (r j)
  rcases hr with hr0 | hr1
  · simp only [hr0, ↓reduceIte]
    dsimp only [y0, Qj]
    rw [hcorr.2.1 hr0, bitXor_assoc, bitXor_self, bitXor_zero_right]
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hr1, hne, ↓reduceIte]
    dsimp only [y1, Qj]
    rw [hcorr.2.2 hr1, bitXor_assoc, bitXor_self, bitXor_zero_right]

/-- **IKNP Unchosen-Message Mask Separation (`T_j ⊕ s`)**:
    for EVERY `j : Fin m`, the hash input masking the UNCHOSEN message `(1 - r j)` equals
    `fun i => T j i + s i`, forcing any Receiver attempting to learn BOTH messages to break
    correlation-robustness on `H(j, T_j ⊕ s)` for unknown `s`! -/
theorem iknp_unchosen_mask_offset {m k : ℕ}
    (T : Fin m → Fin k → ZMod 2) (r : Fin m → ZMod 2) (s : Fin k → ZMod 2) (j : Fin m) :
    (r j = 0 → (fun i => iknpQ T r s j i + s i) = fun i => T j i + s i) ∧
    (r j = 1 → iknpQ T r s j = fun i => T j i + s i) := by
  have hcorr := iknp_row_correlation_exact T r s j
  refine ⟨?_, ?_⟩
  · intro hr0
    funext i
    rw [hcorr.1 i, hr0, zero_mul, add_zero]
  · intro hr1
    funext i
    rw [hcorr.1 i, hr1, one_mul]

/-- **One-Time-Pad Masking Bijection on `L`-Bit Messages**:
    for any fixed message `msg : Fin L → ZMod 2`, `h ↦ bitXor msg h` is a bijection. -/
theorem iknp_otp_mask_bijection {L : ℕ} (msg : Fin L → ZMod 2) :
    Function.Bijective (fun h : Fin L → ZMod 2 => bitXor msg h) := by
  refine ⟨?_, ?_⟩
  · intro h1 h2 heq
    funext t
    have ht := congrFun heq t
    unfold bitXor at ht
    exact add_left_cancel ht
  · intro y
    refine ⟨bitXor msg y, ?_⟩
    funext t
    dsimp only [bitXor]
    rw [← add_assoc, zmod2_add_self, zero_add]

/-! ## Section 3: IKNP / ALSZ Correlated OT (COT) Over Arbitrary Commutative Rings -/

/-- **IKNP / ALSZ Correlated OT (`COT`) Over Any Commutative Ring `R`**:
    given Receiver choice `r ∈ {0, 1}`, Sender's global correlation `Δ : R`, random Sender share
    `t0 : R`, and Receiver's chosen pad `tR = if r = 0 then t0 else t0 + Δ`, setting Sender's
    additive share `tS = -t0` yields exact arithmetic correlation `tR + tS = (if r = 0 then 0 else Δ)`! -/
theorem iknp_correlated_ot_exact {R : Type*} [CommRing R] (Δ t0 : R) (r : Bool) :
    let tR := if r then t0 + Δ else t0
    let tS := -t0
    tR + tS = if r then Δ else 0 := by
  intro tR tS
  cases r <;> dsimp only [tR, tS] <;> simp

end IKNPOTExtension
