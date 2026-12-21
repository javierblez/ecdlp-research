import Mathlib

/-!
# OCB3 (RFC 7253) & XTS-AES (IEEE 1619) Tweakable Block-Cipher AEAD +
# SipHash (2012) `SipRound` ARX Bijectivity & RC4 Swap Permutation Invariance in Lean 4

Self-contained machine-checked formalization of tweakable block-cipher modes, ARX keyed MACs,
and stream-cipher permutation invariants:

1. **Liskov-Rivest-Wagner (2002) XEX, IEEE 1619 XTS-AES, & Rogaway OCB3 (RFC 7253)**:
   - **XEX Tweakable Block Cipher Exact Bijection (`xex_tweakable_bijective`)**:
     over any characteristic-2 block ring `R` (`∀ x, x + x = 0`), `E_Δ(x) = E(x + Δ) + Δ` and
     `D_Δ(y) = D(y + Δ) + Δ` are exact two-sided inverses for every tweak mask `Δ : R`.
   - **IEEE 1619 XTS-AES Multi-Block Disk Encryption Exactness (`xts_multiblock_exact`)**:
     multi-block sector encryption with geometric `GF(2^128)` tweak progression `T * α^j`
     decrypts identically for arbitrary sector lengths.
   - **Rogaway OCB3 (RFC 7253) Parallel AEAD Decryption & Checksum-Tag Consistency
     (`ocb3_aead_exact`)**: decrypting an OCB3 ciphertext stream recovers every plaintext block
     AND the exact running XOR checksum (certifying identical authentication tag computation).

2. **SipHash (Aumasson-Bernstein, INDOCRYPT 2012) & RC4 Permutation Invariant**:
   - **Full SipHash `SipRound` Two-Sided ARX Bijection (`sipround_bijective`)**:
     exact two-sided inverse for all 4 ARX half-steps (`rotl 13, 16, 32, 17, 21`).
   - **RC4 KSA / PRGA Swap Involution & Bijection Preservation (`rc4_swap_involutive`,
     `rc4_swap_preserves_bijective`)**: every transposition `S ∘ Equiv.swap i j` is an involution
     and preserves `Function.Bijective S` across every KSA and PRGA step!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace OCBXTSSipHash

/-! ### Section 1: XEX, IEEE 1619 XTS-AES, & Rogaway OCB3 (RFC 7253) -/

/-- Liskov-Rivest-Wagner XEX tweakable encryption `E_Δ(x) = E(x + Δ) + Δ`. -/
def xexEnc {R : Type*} [Add R] (E : R → R) (Δ x : R) : R :=
  E (x + Δ) + Δ

/-- XEX tweakable decryption `D_Δ(y) = D(y + Δ) + Δ`. -/
def xexDec {R : Type*} [Add R] (D : R → R) (Δ y : R) : R :=
  D (y + Δ) + Δ

/-- **XEX Tweakable Block Cipher Exact Two-Sided Bijection**:
    over ANY characteristic-2 block ring `R` and block cipher `(E, D)`, `xexEnc E Δ` and
    `xexDec D Δ` are exact two-sided inverses for every tweak mask `Δ : R`. -/
theorem xex_tweakable_bijective {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0)
    (E D : R → R) (hDE : ∀ x, D (E x) = x) (hED : ∀ y, E (D y) = y)
    (Δ x y : R) :
    xexDec D Δ (xexEnc E Δ x) = x ∧ xexEnc E Δ (xexDec D Δ y) = y := by
  have hcancel : ∀ a b : R, a + b + b = a := fun a b => by
    calc a + b + b = a + (b + b) := by ring
      _ = a := by rw [hchar2 b, add_zero]
  unfold xexEnc xexDec
  exact ⟨by rw [hcancel, hDE, hcancel], by rw [hcancel, hED, hcancel]⟩

/-- IEEE 1619 XTS-AES multi-block encryption with geometric tweak progression `tweak * α^j`. -/
def xtsEnc {R : Type*} [CommRing R] (E : R → R) (α : R) : R → List R → List R
  | _, [] => []
  | tweak, p :: ps => xexEnc E tweak p :: xtsEnc E α (tweak * α) ps

/-- IEEE 1619 XTS-AES multi-block decryption with geometric tweak progression `tweak * α^j`. -/
def xtsDec {R : Type*} [CommRing R] (D : R → R) (α : R) : R → List R → List R
  | _, [] => []
  | tweak, c :: cs => xexDec D tweak c :: xtsDec D α (tweak * α) cs

/-- **IEEE 1619 XTS-AES Multi-Block Sector Decryption Exactness**:
    for ANY initial tweak `T0`, multiplier `α`, and sector plaintext block list `Ps : List R`,
    `xtsDec D α T0 (xtsEnc E α T0 Ps) = Ps`. -/
theorem xts_multiblock_exact {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0)
    (E D : R → R) (hDE : ∀ x, D (E x) = x) (hED : ∀ y, E (D y) = y)
    (α : R) :
    ∀ (Ps : List R) (tweak : R), xtsDec D α tweak (xtsEnc E α tweak Ps) = Ps
  | [], _ => rfl
  | p :: ps, tweak => by
    simp only [xtsEnc, xtsDec]
    rw [(xex_tweakable_bijective hchar2 E D hDE hED tweak p p).1,
        xts_multiblock_exact hchar2 E D hDE hED α ps (tweak * α)]

/-- Rogaway OCB3 (RFC 7253) parallel block encryption returning `(ciphertexts, xorChecksum)`. -/
def ocb3Enc {R : Type*} [CommRing R] (E : R → R) (Δ : ℕ → R) :
    ℕ → R → List R → List R × R
  | _, chk, [] => ([], chk)
  | idx, chk, p :: ps =>
    let c := xexEnc E (Δ idx) p
    let (cs, chkFinal) := ocb3Enc E Δ (idx + 1) (chk + p) ps
    (c :: cs, chkFinal)

/-- Rogaway OCB3 (RFC 7253) parallel block decryption returning `(plaintexts, xorChecksum)`. -/
def ocb3Dec {R : Type*} [CommRing R] (D : R → R) (Δ : ℕ → R) :
    ℕ → R → List R → List R × R
  | _, chk, [] => ([], chk)
  | idx, chk, c :: cs =>
    let p := xexDec D (Δ idx) c
    let (ps, chkFinal) := ocb3Dec D Δ (idx + 1) (chk + p) cs
    (p :: ps, chkFinal)

/-- **Rogaway OCB3 (RFC 7253) Parallel AEAD Exact Decryption & Checksum-Tag Consistency**:
    decrypting OCB3 ciphertexts from `(idx, chk)` recovers EVERY plaintext block `Ps` AND the
    EXACT final XOR checksum `chkFinal` (hence the exact authentication tag `E(chkFinal + Δ*) + Auth(AD)`)! -/
theorem ocb3_aead_exact {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0)
    (E D : R → R) (hDE : ∀ x, D (E x) = x) (hED : ∀ y, E (D y) = y)
    (Δ : ℕ → R) :
    ∀ (Ps : List R) (idx : ℕ) (chk : R),
      ocb3Dec D Δ idx chk (ocb3Enc E Δ idx chk Ps).1 =
        (Ps, (ocb3Enc E Δ idx chk Ps).2)
  | [], _, _ => rfl
  | p :: ps, idx, chk => by
    simp only [ocb3Enc, ocb3Dec]
    have hrec : xexDec D (Δ idx) (xexEnc E (Δ idx) p) = p :=
      (xex_tweakable_bijective hchar2 E D hDE hED (Δ idx) p p).1
    rw [hrec, ocb3_aead_exact hchar2 E D hDE hED Δ ps (idx + 1) (chk + p)]

/-! ### Section 2: SipHash (2012) `SipRound` ARX Bijectivity & RC4 Swap Invariance -/

/-- Full Aumasson-Bernstein (2012) SipHash `SipRound` over `[AddCommGroup W]` with self-inverse
    `xor` and exact bit rotations `r13, r16, r32, r17, r21`. -/
def sipRound {W : Type*} [AddCommGroup W]
    (xor : W → W → W) (r13 r16 r32 r17 r21 : W → W)
    (st : W × W × W × W) : W × W × W × W :=
  let (v0, v1, v2, v3) := st
  let v0_1 := v0 + v1; let v1_1 := xor (r13 v1) v0_1; let v0_2 := r32 v0_1
  let v2_1 := v2 + v3; let v3_1 := xor (r16 v3) v2_1
  let v0_3 := v0_2 + v3_1; let v3_2 := xor (r21 v3_1) v0_3
  let v2_2 := v2_1 + v1_1; let v1_2 := xor (r17 v1_1) v2_2; let v2_3 := r32 v2_2
  (v0_3, v1_2, v2_3, v3_2)

/-- Exact inverse of SipHash `SipRound`. -/
def sipRoundInv {W : Type*} [AddCommGroup W]
    (xor : W → W → W) (u13 u16 u32 u17 u21 : W → W)
    (st : W × W × W × W) : W × W × W × W :=
  let (v0_3, v1_2, v2_3, v3_2) := st
  let v2_2 := u32 v2_3; let v1_1 := u17 (xor v1_2 v2_2); let v2_1 := v2_2 - v1_1
  let v3_1 := u21 (xor v3_2 v0_3); let v0_2 := v0_3 - v3_1
  let v3   := u16 (xor v3_1 v2_1); let v2   := v2_1 - v3
  let v0_1 := u32 v0_2; let v1   := u13 (xor v1_1 v0_1); let v0   := v0_1 - v1
  (v0, v1, v2, v3)

/-- **SipHash (INDOCRYPT 2012) `SipRound` Exact Two-Sided ARX Bijection**:
    `sipRoundInv (sipRound st) = st` and `sipRound (sipRoundInv st) = st` for EVERY 4-word
    internal state `st : W × W × W × W`. -/
theorem sipround_bijective {W : Type*} [AddCommGroup W]
    (xor : W → W → W) (hxor : ∀ x y, xor (xor x y) y = x)
    (r13 u13 r16 u16 r32 u32 r17 u17 r21 u21 : W → W)
    (h13L : ∀ x, u13 (r13 x) = x) (h13R : ∀ x, r13 (u13 x) = x)
    (h16L : ∀ x, u16 (r16 x) = x) (h16R : ∀ x, r16 (u16 x) = x)
    (h32L : ∀ x, u32 (r32 x) = x) (h32R : ∀ x, r32 (u32 x) = x)
    (h17L : ∀ x, u17 (r17 x) = x) (h17R : ∀ x, r17 (u17 x) = x)
    (h21L : ∀ x, u21 (r21 x) = x) (h21R : ∀ x, r21 (u21 x) = x)
    (st : W × W × W × W) :
    sipRoundInv xor u13 u16 u32 u17 u21 (sipRound xor r13 r16 r32 r17 r21 st) = st ∧
    sipRound xor r13 r16 r32 r17 r21 (sipRoundInv xor u13 u16 u32 u17 u21 st) = st := by
  rcases st with ⟨v0, v1, v2, v3⟩
  constructor
  · dsimp only [sipRound, sipRoundInv]
    simp only [h32L, hxor, h17L, h21L, h16L, h13L, add_sub_cancel_right]
  · dsimp only [sipRound, sipRoundInv]
    simp only [sub_add_cancel, h13R, h16R, h32R, h21R, h17R, hxor]

/-- RC4 state-array transposition swapping entries `i` and `j`. -/
def rc4Swap {α β : Type*} [DecidableEq α] (S : α → β) (i j : α) : α → β :=
  fun k => S (Equiv.swap i j k)

/-- **RC4 Swap Exact Involution**: swapping `(i, j)` twice restores the exact S-box array `S`. -/
theorem rc4_swap_involutive {α β : Type*} [DecidableEq α] (S : α → β) (i j : α) :
    rc4Swap (rc4Swap S i j) i j = S := by
  funext k
  simp only [rc4Swap, Equiv.swap_apply_self]

/-- **RC4 KSA / PRGA Permutation Invariant**:
    if the RC4 state array `S` is a bijection (element of `S_256`), then EVERY swap step
    `rc4Swap S i j` preserves `Function.Bijective`! -/
theorem rc4_swap_preserves_bijective {α β : Type*} [DecidableEq α]
    (S : α → β) (hS : Function.Bijective S) (i j : α) :
    Function.Bijective (rc4Swap S i j) :=
  hS.comp (Equiv.swap i j).bijective

end OCBXTSSipHash
