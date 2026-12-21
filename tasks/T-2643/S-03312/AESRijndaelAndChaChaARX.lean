import Mathlib

/-!
# AES / Rijndael (FIPS 197) MixColumns & Full SPN Round Invertibility +
# ChaCha20 (RFC 8439) & Speck ARX Quarter-Round Bijectivity in Lean 4 + Mathlib

Self-contained machine-checked formalization of the two most widely deployed symmetric-key
cryptographic primitives on Earth:

1. **AES / Rijndael (FIPS 197)** over ANY characteristic-2 commutative ring `F` (`∀ x, x + x = 0`,
   modeling `GF(2^8) = GF(2)[α] / (α^8 + α^4 + α^3 + α + 1)`):
   - **Exact FIPS 197 `MixColumns` × `InvMixColumns = I_4` Matrix Identity
     (`aes_mixcolumns_exact_inverse`)**: for `c_2 = α`, `c_3 = α + 1`, `c_9 = α^3 + 1`,
     `c_b = α^3 + α + 1`, `c_d = α^3 + α^2 + 1`, `c_e = α^3 + α^2 + α`, the `4×4` circulant
     matrices `mixColMat α` and `invMixColMat α` satisfy BOTH `mixColMat α * invMixColMat α = 1`
     AND `invMixColMat α * mixColMat α = 1` identically in EVERY characteristic-2 ring!
   - **Exact `ShiftRows` Bijection (`aes_shiftrows_bijective`)** on `4×4` states `Fin 4 → Fin 4 → F`.
   - **Exact `AddRoundKey` Involution (`aes_addroundkey_involutive`)**.
   - **Full AES SPN Round Two-Sided Bijection (`aes_round_bijective`)**: composing `SubBytes`,
     `ShiftRows`, `MixColumns`, and `AddRoundKey` has an exact two-sided inverse.

2. **ChaCha20 (RFC 8439) & Speck ARX Bijectivity** over any word group `[AddCommGroup W]`
   equipped with a self-inverse XOR operation `xor` (`∀ x y, xor (xor x y) y = x`) and exact
   bit-rotation bijections `(rot, unrot)`:
   - **Single ARX Step Bijectivity (`chacha_arx_step_bijective`)**.
   - **Full 4-Step RFC 8439 ChaCha20 Quarter-Round Two-Sided Bijection
     (`chacha_quarter_round_bijective`)**: `QR_inv (QR st) = st` and `QR (QR_inv st) = st`.
   - **Speck ARX Round Exact Two-Sided Bijection (`speck_round_bijective`)**.

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace AESChaChaARX

open Matrix

/-! ### Section 1: AES / Rijndael (FIPS 197) Exact SPN Algebra -/

/-- FIPS 197 AES `MixColumns` `4×4` circulant matrix parameterized by `α` (`{02} = α`, `{03} = α + 1`). -/
def mixColMat {F : Type*} [CommRing F] (α : F) : Matrix (Fin 4) (Fin 4) F :=
  !![α, α + 1, 1, 1;
     1, α, α + 1, 1;
     1, 1, α, α + 1;
     α + 1, 1, 1, α]

/-- FIPS 197 AES `InvMixColumns` `4×4` circulant matrix (`{0e}, {0b}, {0d}, {09}`). -/
def invMixColMat {F : Type*} [CommRing F] (α : F) : Matrix (Fin 4) (Fin 4) F :=
  let c9 : F := α ^ 3 + 1
  let cb : F := α ^ 3 + α + 1
  let cd : F := α ^ 3 + α ^ 2 + 1
  let ce : F := α ^ 3 + α ^ 2 + α
  !![ce, cb, cd, c9;
     c9, ce, cb, cd;
     cd, c9, ce, cb;
     cb, cd, c9, ce]

private lemma two_mul_zero_char2 {F : Type*} [CommRing F]
    (hchar2 : ∀ x : F, x + x = 0) (x : F) : (2 : F) * x = 0 := by
  calc (2 : F) * x = x + x := by ring
    _ = 0 := hchar2 x

private lemma aes_diag_dot {F : Type*} [CommRing F] (hchar2 : ∀ x : F, x + x = 0) (α : F) :
    α * (α ^ 3 + α ^ 2 + α) + (α + 1) * (α ^ 3 + 1) +
    1 * (α ^ 3 + α ^ 2 + 1) + 1 * (α ^ 3 + α + 1) = 1 := by
  have h : α * (α ^ 3 + α ^ 2 + α) + (α + 1) * (α ^ 3 + 1) +
      1 * (α ^ 3 + α ^ 2 + 1) + 1 * (α ^ 3 + α + 1) =
      (2 : F) * (α ^ 4 + 2 * α ^ 3 + α ^ 2 + α + 1) + 1 := by ring
  rw [h, two_mul_zero_char2 hchar2, zero_add]

private lemma aes_off1_dot {F : Type*} [CommRing F] (hchar2 : ∀ x : F, x + x = 0) (α : F) :
    α * (α ^ 3 + α + 1) + (α + 1) * (α ^ 3 + α ^ 2 + α) +
    1 * (α ^ 3 + 1) + 1 * (α ^ 3 + α ^ 2 + 1) = 0 := by
  have h : α * (α ^ 3 + α + 1) + (α + 1) * (α ^ 3 + α ^ 2 + α) +
      1 * (α ^ 3 + 1) + 1 * (α ^ 3 + α ^ 2 + 1) =
      (2 : F) * (α ^ 4 + 2 * α ^ 3 + 2 * α ^ 2 + α + 1) := by ring
  rw [h, two_mul_zero_char2 hchar2]

private lemma aes_off2_dot {F : Type*} [CommRing F] (hchar2 : ∀ x : F, x + x = 0) (α : F) :
    α * (α ^ 3 + α ^ 2 + 1) + (α + 1) * (α ^ 3 + α + 1) +
    1 * (α ^ 3 + α ^ 2 + α) + 1 * (α ^ 3 + 1) = 0 := by
  have h : α * (α ^ 3 + α ^ 2 + 1) + (α + 1) * (α ^ 3 + α + 1) +
      1 * (α ^ 3 + α ^ 2 + α) + 1 * (α ^ 3 + 1) =
      (2 : F) * (α ^ 4 + 2 * α ^ 3 + α ^ 2 + 2 * α + 1) := by ring
  rw [h, two_mul_zero_char2 hchar2]

private lemma aes_off3_dot {F : Type*} [CommRing F] (hchar2 : ∀ x : F, x + x = 0) (α : F) :
    α * (α ^ 3 + 1) + (α + 1) * (α ^ 3 + α ^ 2 + 1) +
    1 * (α ^ 3 + α + 1) + 1 * (α ^ 3 + α ^ 2 + α) = 0 := by
  have h : α * (α ^ 3 + 1) + (α + 1) * (α ^ 3 + α ^ 2 + 1) +
      1 * (α ^ 3 + α + 1) + 1 * (α ^ 3 + α ^ 2 + α) =
      (2 : F) * (α ^ 4 + 2 * α ^ 3 + α ^ 2 + 2 * α + 1) := by ring
  rw [h, two_mul_zero_char2 hchar2]

/-- **FIPS 197 AES `MixColumns` × `InvMixColumns = I_4` Exact Two-Sided Matrix Inverse**:
    over ANY characteristic-2 commutative ring `F` and ANY element `α : F` (in particular
    `α = x ∈ GF(2^8)`), `mixColMat α * invMixColMat α = 1` AND `invMixColMat α * mixColMat α = 1`! -/
theorem aes_mixcolumns_exact_inverse {F : Type*} [CommRing F]
    (hchar2 : ∀ x : F, x + x = 0) (α : F) :
    mixColMat α * invMixColMat α = 1 ∧ invMixColMat α * mixColMat α = 1 := by
  have h0 := aes_diag_dot hchar2 α
  have h1 := aes_off1_dot hchar2 α
  have h2 := aes_off2_dot hchar2 α
  have h3 := aes_off3_dot hchar2 α
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, mixColMat, invMixColMat, Matrix.one_apply] <;>
      first
        | (linear_combination h0)
        | (linear_combination h1)
        | (linear_combination h2)
        | (linear_combination h3)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, mixColMat, invMixColMat, Matrix.one_apply] <;>
      first
        | (linear_combination h0)
        | (linear_combination h1)
        | (linear_combination h2)
        | (linear_combination h3)

/-- AES `ShiftRows` on a `4×4` state matrix `st r c` (`row r` cyclically left-shifted by `r`). -/
def shiftRows {F : Type*} (st : Fin 4 → Fin 4 → F) : Fin 4 → Fin 4 → F :=
  fun r c => st r (c + r)

/-- AES `InvShiftRows` (`row r` cyclically right-shifted by `r`). -/
def invShiftRows {F : Type*} (st : Fin 4 → Fin 4 → F) : Fin 4 → Fin 4 → F :=
  fun r c => st r (c - r)

/-- **AES `ShiftRows` Exact Two-Sided Bijection**:
    `invShiftRows (shiftRows st) = st` and `shiftRows (invShiftRows st) = st`. -/
theorem aes_shiftrows_bijective {F : Type*} (st : Fin 4 → Fin 4 → F) :
    invShiftRows (shiftRows st) = st ∧ shiftRows (invShiftRows st) = st := by
  constructor
  · funext r c
    simp only [invShiftRows, shiftRows, sub_add_cancel]
  · funext r c
    simp only [shiftRows, invShiftRows, add_sub_cancel_right]

/-- **AES `AddRoundKey` Exact Involution** in characteristic 2. -/
theorem aes_addroundkey_involutive {F : Type*} [CommRing F]
    (hchar2 : ∀ x : F, x + x = 0) (st rk : Fin 4 → Fin 4 → F) :
    (fun r c => (st r c + rk r c) + rk r c) = st := by
  funext r c
  rw [add_assoc, hchar2 (rk r c), add_zero]

private lemma mulVec_mul_eq4 {F : Type*} [CommRing F]
    (A B : Matrix (Fin 4) (Fin 4) F) (v : Fin 4 → F) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Full AES SPN Round Exact Two-Sided Bijection**:
    composing `SubBytes` (any byte bijection `S, S_inv`), `ShiftRows`, `MixColumns` (`α`),
    and `AddRoundKey` (`rk`) on a `4×4` state matrix over any characteristic-2 ring `F` is an
    EXACT two-sided bijection! -/
theorem aes_round_bijective {F : Type*} [CommRing F]
    (hchar2 : ∀ x : F, x + x = 0) (α : F)
    (S S_inv : F → F) (hSL : ∀ x, S_inv (S x) = x) (hSR : ∀ y, S (S_inv y) = y)
    (rk : Fin 4 → Fin 4 → F) :
    let subBytes : (Fin 4 → Fin 4 → F) → (Fin 4 → Fin 4 → F) := fun st r c => S (st r c)
    let invSubBytes : (Fin 4 → Fin 4 → F) → (Fin 4 → Fin 4 → F) := fun st r c => S_inv (st r c)
    let mixCols : (Fin 4 → Fin 4 → F) → (Fin 4 → Fin 4 → F) :=
      fun st r c => (mixColMat α *ᵥ (fun row => st row c)) r
    let invMixCols : (Fin 4 → Fin 4 → F) → (Fin 4 → Fin 4 → F) :=
      fun st r c => (invMixColMat α *ᵥ (fun row => st row c)) r
    let addRK : (Fin 4 → Fin 4 → F) → (Fin 4 → Fin 4 → F) := fun st r c => st r c + rk r c
    let aesRound := fun st => addRK (mixCols (shiftRows (subBytes st)))
    let aesRoundInv := fun st => invSubBytes (invShiftRows (invMixCols (addRK st)))
    (∀ st, aesRoundInv (aesRound st) = st) ∧ (∀ st, aesRound (aesRoundInv st) = st) := by
  intro subBytes invSubBytes mixCols invMixCols addRK aesRound aesRoundInv
  have hmc := aes_mixcolumns_exact_inverse hchar2 α
  have hmixL : ∀ st, invMixCols (mixCols st) = st := by
    intro st
    funext r c
    dsimp only [invMixCols, mixCols]
    have heq : invMixColMat α *ᵥ (mixColMat α *ᵥ fun row => st row c) = fun row => st row c := by
      rw [← mulVec_mul_eq4, hmc.2, Matrix.one_mulVec]
    exact congrFun heq r
  have hmixR : ∀ st, mixCols (invMixCols st) = st := by
    intro st
    funext r c
    dsimp only [invMixCols, mixCols]
    have heq : mixColMat α *ᵥ (invMixColMat α *ᵥ fun row => st row c) = fun row => st row c := by
      rw [← mulVec_mul_eq4, hmc.1, Matrix.one_mulVec]
    exact congrFun heq r
  have hark : ∀ s, addRK (addRK s) = s := fun s => aes_addroundkey_involutive hchar2 s rk
  constructor
  · intro st
    dsimp only [aesRoundInv, aesRound]
    rw [hark, hmixL, (aes_shiftrows_bijective _).1]
    funext r c
    exact hSL (st r c)
  · intro st
    dsimp only [aesRound, aesRoundInv]
    have hsub : subBytes (invSubBytes (invShiftRows (invMixCols (addRK st)))) =
        invShiftRows (invMixCols (addRK st)) := by
      funext r c; exact hSR _
    rw [hsub, (aes_shiftrows_bijective _).2, hmixR, hark]

/-! ### Section 2: ChaCha20 (RFC 8439) & Speck ARX Quarter-Round Bijectivity -/

/-- One atomic ChaCha ARX triple-update `(a, b, d) ↦ (a + b, b, rot (xor d (a + b)))`. -/
def chachaStep {W : Type*} [AddCommGroup W] (xor : W → W → W) (rot : W → W)
    (a b d : W) : W × W × W :=
  let a' := a + b
  (a', b, rot (xor d a'))

/-- Exact inverse of one ChaCha ARX triple-update. -/
def chachaStepInv {W : Type*} [AddCommGroup W] (xor : W → W → W) (unrot : W → W)
    (a' b' d' : W) : W × W × W :=
  (a' - b', b', xor (unrot d') a')

/-- **ChaCha Atomic ARX Step Exact Bijectivity**:
    given self-inverse `xor` (`∀ x y, xor (xor x y) y = x`) and inverse rotations `(rot, unrot)`,
    `chachaStep` is an exact two-sided bijection with inverse `chachaStepInv`. -/
theorem chacha_arx_step_bijective {W : Type*} [AddCommGroup W]
    (xor : W → W → W) (hxor : ∀ x y, xor (xor x y) y = x)
    (rot unrot : W → W) (hrotL : ∀ x, unrot (rot x) = x) (hrotR : ∀ x, rot (unrot x) = x)
    (a b d : W) :
    (let t := chachaStep xor rot a b d; chachaStepInv xor unrot t.1 t.2.1 t.2.2 = (a, b, d)) ∧
    (let t := chachaStepInv xor unrot a b d; chachaStep xor rot t.1 t.2.1 t.2.2 = (a, b, d)) := by
  constructor
  · dsimp only [chachaStep, chachaStepInv]
    refine Prod.ext (add_sub_cancel_right a b) (Prod.ext rfl ?_)
    rw [hrotL, hxor]
  · dsimp only [chachaStep, chachaStepInv]
    refine Prod.ext (sub_add_cancel a b) (Prod.ext rfl ?_)
    rw [sub_add_cancel, hxor, hrotR]

/-- Full 4-step RFC 8439 ChaCha20 Quarter-Round `QR(a, b, c, d)` with rotation maps
    `r16, r12, r8, r7`. -/
def chachaQR {W : Type*} [AddCommGroup W] (xor : W → W → W) (r16 r12 r8 r7 : W → W)
    (st : W × W × W × W) : W × W × W × W :=
  let (a, b, c, d) := st
  let a1 := a + b;  let d1 := r16 (xor d a1)
  let c1 := c + d1; let b1 := r12 (xor b c1)
  let a2 := a1 + b1; let d2 := r8 (xor d1 a2)
  let c2 := c1 + d2; let b2 := r7 (xor b1 c2)
  (a2, b2, c2, d2)

/-- Exact inverse of RFC 8439 ChaCha20 Quarter-Round `QR⁻¹(a2, b2, c2, d2)`. -/
def chachaQRInv {W : Type*} [AddCommGroup W] (xor : W → W → W) (u16 u12 u8 u7 : W → W)
    (st : W × W × W × W) : W × W × W × W :=
  let (a2, b2, c2, d2) := st
  let b1 := xor (u7 b2) c2;   let c1 := c2 - d2
  let d1 := xor (u8 d2) a2;   let a1 := a2 - b1
  let b  := xor (u12 b1) c1;  let c  := c1 - d1
  let d  := xor (u16 d1) a1;  let a  := a1 - b
  (a, b, c, d)

/-- **Full RFC 8439 ChaCha20 Quarter-Round Exact Two-Sided Bijection**:
    `chachaQRInv (chachaQR st) = st` and `chachaQR (chachaQRInv st) = st` for EVERY 4-word
    state `st : W × W × W × W`. -/
theorem chacha_quarter_round_bijective {W : Type*} [AddCommGroup W]
    (xor : W → W → W) (hxor : ∀ x y, xor (xor x y) y = x)
    (r16 u16 r12 u12 r8 u8 r7 u7 : W → W)
    (h16L : ∀ x, u16 (r16 x) = x) (h16R : ∀ x, r16 (u16 x) = x)
    (h12L : ∀ x, u12 (r12 x) = x) (h12R : ∀ x, r12 (u12 x) = x)
    (h8L  : ∀ x, u8  (r8  x) = x) (h8R  : ∀ x, r8  (u8  x) = x)
    (h7L  : ∀ x, u7  (r7  x) = x) (h7R  : ∀ x, r7  (u7  x) = x)
    (st : W × W × W × W) :
    chachaQRInv xor u16 u12 u8 u7 (chachaQR xor r16 r12 r8 r7 st) = st ∧
    chachaQR xor r16 r12 r8 r7 (chachaQRInv xor u16 u12 u8 u7 st) = st := by
  rcases st with ⟨a, b, c, d⟩
  constructor
  · dsimp only [chachaQR, chachaQRInv]
    simp only [h7L, h8L, h12L, h16L, hxor, add_sub_cancel_right]
  · dsimp only [chachaQR, chachaQRInv]
    simp only [sub_add_cancel, hxor, h16R, h12R, h8R, h7R]

/-- NSA Speck (2013) ARX block cipher round `(x, y) ↦ (x', y')` with round key `k`. -/
def speckRound {W : Type*} [AddCommGroup W] (xor : W → W → W) (rorA rolB : W → W)
    (k : W) (p : W × W) : W × W :=
  let x' := xor (rorA p.1 + p.2) k
  let y' := xor (rolB p.2) x'
  (x', y')

/-- Exact inverse of one NSA Speck ARX round. -/
def speckRoundInv {W : Type*} [AddCommGroup W] (xor : W → W → W) (rolA rorB : W → W)
    (k : W) (p : W × W) : W × W :=
  let y := rorB (xor p.2 p.1)
  let x := rolA (xor p.1 k - y)
  (x, y)

/-- **NSA Speck (2013) ARX Round Exact Two-Sided Bijection**:
    `speckRoundInv k (speckRound k p) = p` and `speckRound k (speckRoundInv k p) = p`. -/
theorem speck_round_bijective {W : Type*} [AddCommGroup W]
    (xor : W → W → W) (hxor : ∀ x y, xor (xor x y) y = x)
    (rorA rolA rolB rorB : W → W)
    (hAL : ∀ x, rolA (rorA x) = x) (hAR : ∀ x, rorA (rolA x) = x)
    (hBL : ∀ x, rorB (rolB x) = x) (hBR : ∀ x, rolB (rorB x) = x)
    (k : W) (p : W × W) :
    speckRoundInv xor rolA rorB k (speckRound xor rorA rolB k p) = p ∧
    speckRound xor rorA rolB k (speckRoundInv xor rolA rorB k p) = p := by
  rcases p with ⟨x, y⟩
  constructor
  · dsimp only [speckRound, speckRoundInv]
    simp only [hxor, hBL, add_sub_cancel_right, hAL]
  · dsimp only [speckRound, speckRoundInv]
    simp only [hAR, sub_add_cancel, hxor, hBR]

end AESChaChaARX
