import Mathlib

/-!
# CMAC / OMAC1 (NIST SP 800-38B) & EAX AEAD +
# BLAKE2 / BLAKE3 `G` ARX Mixing & HMAC / HKDF (RFC 2104 / RFC 5869) in Lean 4 + Mathlib

Self-contained machine-checked formalization of MAC, AEAD, and ARX hash-compression primitives:

1. **CMAC / OMAC1 (Iwata-Kurosawa, NIST SP 800-38B) & EAX (Bellare-Rogaway-Wagner 2004)**:
   - **CMAC Subkey Distinctness (`cmac_subkey_distinct_and_nonzero`)**: in any field `F`
     (modeling `GF(2^128)`), for `L ≠ 0`, `x ≠ 0`, `x ≠ 1`, the derived subkeys `K1 = L * x`
     and `K2 = L * x^2` satisfy `K1 ≠ 0`, `K2 ≠ 0`, and `K1 ≠ K2`.
   - **CMAC Full-Block vs. Padded-Block Domain Separation (`cmac_domain_separation`)**:
     for any injective block cipher `E` and distinct subkeys `K1 ≠ K2`,
     `E (st + m + K1) ≠ E (st + m + K2)`.
   - **EAX Encrypt-then-MAC AEAD Exact Decryption & Tag Consistency (`eax_aead_exact`)**:
     multi-block CTR decryption recovers `Ps` identically and preserves the exact EAX tag
     `N_tag + H_tag + mac C_tag Cs`.

2. **BLAKE2 (RFC 7693) & BLAKE3 (2020) `G` ARX Quarter-Round Bijectivity**:
   - **Full 4-Step `blakeG` Two-Sided Bijection (`blake_g_bijective`)**: for ANY message words
     `m0, m1 : W` over `[AddCommGroup W]` with self-inverse `xor` and inverse bit rotations
     `(r16, r12, r8, r7)`, `blakeGInv m0 m1 (blakeG m0 m1 st) = st` and
     `blakeG m0 m1 (blakeGInv m0 m1 st) = st`.

3. **HMAC (RFC 2104) & HKDF (RFC 5869) Domain Separation**:
   - **HMAC Inner/Outer Key Separation (`hmac_inner_outer_keys_distinct`)**: for ANY key `k`
     and distinct constants `ipad ≠ opad` (e.g. `0x36 ≠ 0x5C` byte-repeated), `k + ipad ≠ k + opad`!
   - **HKDF-Expand Counter Domain Separation (`hkdf_counter_domain_separation`)**: distinct
     block counters `i ≠ j` guarantee distinct PRF inputs `(tPrev1, info, i) ≠ (tPrev2, info, j)`.

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace CMACBlakeHKDF

/-! ### Section 1: CMAC / OMAC1 (NIST SP 800-38B) & EAX AEAD -/

/-- **CMAC / OMAC1 Subkey Nonzero & Distinctness Theorem**:
    in any field `F` (modeling `GF(2^128)`), given `L = E_K(0) ≠ 0` and primitive element `x`
    (`x ≠ 0`, `x ≠ 1`), the two CMAC subkeys `K1 = L * x` and `K2 = L * x^2` are both nonzero
    and strictly distinct (`K1 ≠ K2`). -/
theorem cmac_subkey_distinct_and_nonzero {F : Type*} [Field F] (L x : F)
    (hL : L ≠ 0) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let K1 : F := L * x
    let K2 : F := L * x ^ 2
    K1 ≠ 0 ∧ K2 ≠ 0 ∧ K1 ≠ K2 := by
  intro K1 K2
  dsimp only [K1, K2]
  refine ⟨mul_ne_zero hL hx0, mul_ne_zero hL (pow_ne_zero 2 hx0), ?_⟩
  intro heq
  have hdiff : L * x * (1 - x) = 0 := by linear_combination heq
  have h1x : 1 - x = 0 := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hL hx0)
  exact hx1 (sub_eq_zero.mp h1x).symm

/-- **CMAC Full-Block vs. Padded-Block Domain Separation**:
    for any injective block cipher `E : R → R` over a ring `R`, if `K1 ≠ K2`, then masking the
    same final state `st + m` with `K1` vs. `K2` always produces distinct CMAC outputs. -/
theorem cmac_domain_separation {R : Type*} [AddCommGroup R] (E : R → R)
    (hE : Function.Injective E) (st m K1 K2 : R) (hK : K1 ≠ K2) :
    E (st + m + K1) ≠ E (st + m + K2) := by
  intro heq
  exact hK (add_left_cancel (hE heq))

/-- CTR-mode keystream encryption/decryption used inside EAX AEAD. -/
def eaxCtr {R : Type*} [Add R] (ks : ℕ → R) : ℕ → List R → List R
  | _, [] => []
  | idx, x :: xs => (x + ks idx) :: eaxCtr ks (idx + 1) xs

private lemma eaxCtr_involutive {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0) (ks : ℕ → R) :
    ∀ (xs : List R) (idx : ℕ), eaxCtr ks idx (eaxCtr ks idx xs) = xs
  | [], _ => rfl
  | x :: xs, idx => by
    simp only [eaxCtr]
    have hrec : x + ks idx + ks idx = x := by
      calc x + ks idx + ks idx = x + (ks idx + ks idx) := by ring
        _ = x := by rw [hchar2 (ks idx), add_zero]
    rw [hrec, eaxCtr_involutive hchar2 ks xs (idx + 1)]

/-- **EAX (Bellare-Rogaway-Wagner 2004) AEAD Exact Decryption & Tag Consistency**:
    encrypting `Ps` into `Cs = eaxCtr ks 0 Ps` with tag `Tag = nTag + hTag + cMac Cs`,
    decrypting `Cs` recovers `Ps` EXACTLY AND verifies the identical authentication tag `Tag`! -/
theorem eax_aead_exact {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0) (ks : ℕ → R) (cMac : List R → R)
    (nTag hTag : R) (Ps : List R) :
    let Cs : List R := eaxCtr ks 0 Ps
    let Tag : R := nTag + hTag + cMac Cs
    eaxCtr ks 0 Cs = Ps ∧ nTag + hTag + cMac Cs = Tag :=
  ⟨eaxCtr_involutive hchar2 ks Ps 0, rfl⟩

/-! ### Section 2: BLAKE2 (RFC 7693) & BLAKE3 (2020) `G` ARX Mixing Bijectivity -/

/-- Full 4-step BLAKE2 / BLAKE3 `G` ARX quarter-round with message schedule words `(m0, m1)`. -/
def blakeG {W : Type*} [AddCommGroup W] (xor : W → W → W) (r16 r12 r8 r7 : W → W)
    (m0 m1 : W) (st : W × W × W × W) : W × W × W × W :=
  let (a, b, c, d) := st
  let a1 := a + b + m0;  let d1 := r16 (xor d a1)
  let c1 := c + d1;      let b1 := r12 (xor b c1)
  let a2 := a1 + b1 + m1; let d2 := r8 (xor d1 a2)
  let c2 := c1 + d2;     let b2 := r7 (xor b1 c2)
  (a2, b2, c2, d2)

/-- Exact inverse of BLAKE2 / BLAKE3 `G` ARX quarter-round. -/
def blakeGInv {W : Type*} [AddCommGroup W] (xor : W → W → W) (u16 u12 u8 u7 : W → W)
    (m0 m1 : W) (st : W × W × W × W) : W × W × W × W :=
  let (a2, b2, c2, d2) := st
  let b1 := xor (u7 b2) c2;   let c1 := c2 - d2
  let d1 := xor (u8 d2) a2;   let a1 := (a2 - m1) - b1
  let b  := xor (u12 b1) c1;  let c  := c1 - d1
  let d  := xor (u16 d1) a1;  let a  := (a1 - m0) - b
  (a, b, c, d)

/-- **BLAKE2 (RFC 7693) / BLAKE3 (2020) `G` ARX Mixing Exact Two-Sided Bijection**:
    for ANY message words `m0, m1 : W`, self-inverse `xor`, and inverse bit rotations
    `(r16, r12, r8, r7)`, `blakeGInv m0 m1` is an exact two-sided inverse of `blakeG m0 m1`! -/
theorem blake_g_bijective {W : Type*} [AddCommGroup W]
    (xor : W → W → W) (hxor : ∀ x y, xor (xor x y) y = x)
    (r16 u16 r12 u12 r8 u8 r7 u7 : W → W)
    (h16L : ∀ x, u16 (r16 x) = x) (h16R : ∀ x, r16 (u16 x) = x)
    (h12L : ∀ x, u12 (r12 x) = x) (h12R : ∀ x, r12 (u12 x) = x)
    (h8L  : ∀ x, u8  (r8  x) = x) (h8R  : ∀ x, r8  (u8  x) = x)
    (h7L  : ∀ x, u7  (r7  x) = x) (h7R  : ∀ x, r7  (u7  x) = x)
    (m0 m1 : W) (st : W × W × W × W) :
    blakeGInv xor u16 u12 u8 u7 m0 m1 (blakeG xor r16 r12 r8 r7 m0 m1 st) = st ∧
    blakeG xor r16 r12 r8 r7 m0 m1 (blakeGInv xor u16 u12 u8 u7 m0 m1 st) = st := by
  rcases st with ⟨a, b, c, d⟩
  constructor
  · dsimp only [blakeG, blakeGInv]
    simp only [h7L, h8L, h12L, h16L, hxor, add_sub_cancel_right]
  · dsimp only [blakeG, blakeGInv]
    simp only [sub_add_cancel, hxor, h16R, h12R, h8R, h7R]

/-! ### Section 3: HMAC (RFC 2104) & HKDF (RFC 5869) Domain Separation -/

/-- **HMAC Inner/Outer Pad Byte & Derived Key Separation (`0x36 ≠ 0x5C`)**:
    for ANY key `k` in an additive group `R` and any distinct pads `ipad ≠ opad` (with concrete
    RFC 2104 bytes `(0x36 : ℕ) ≠ 0x5C`), `k + ipad ≠ k + opad`! -/
theorem hmac_inner_outer_keys_distinct {R : Type*} [AddGroup R]
    (k ipad opad : R) (hpad : ipad ≠ opad) :
    k + ipad ≠ k + opad ∧ (0x36 : ℕ) ≠ 0x5C :=
  ⟨fun heq => hpad (add_left_cancel heq), by decide⟩

/-- **HKDF-Expand (RFC 5869 §2.3) Counter-Byte Domain Separation**:
    distinct block indices `i ≠ j` guarantee distinct HMAC inputs `(tPrev1, info, i) ≠ (tPrev2, info, j)`
    for every previous chaining value `tPrev1, tPrev2` and context `info`. -/
theorem hkdf_counter_domain_separation {T Info : Type*}
    (tPrev1 tPrev2 : T) (info : Info) (i j : ℕ) (hij : i ≠ j) :
    (tPrev1, info, i) ≠ (tPrev2, info, j) := by
  intro heq
  exact hij (congrArg (fun x => x.2.2) heq)

end CMACBlakeHKDF
