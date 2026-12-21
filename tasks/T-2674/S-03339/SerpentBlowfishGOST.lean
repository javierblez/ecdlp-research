import Mathlib

/-!
# Serpent (1998) 9-Step Linear Transform `LT`, Blowfish (1993) Whitened Feistel,
# & GOST 28147-89 / Magma (RFC 5830) Reversed-Key Decryption in Lean 4 + Mathlib

Self-contained machine-checked formalization of three classical block-cipher designs:

1. **Serpent (Anderson-Biham-Knudsen, AES Finalist 1998) Linear Diffusion `LT`**:
   - **Full 9-Step `LT`/`LT⁻¹` Two-Sided Bijection (`serpent_lt_bijection`)**:
     over ANY 2-torsion `[AddCommGroup W]` (`∀ x, x + x = 0`, modeling `BitVec 32` under XOR),
     with mutual-inverse rotations `(rotL13/R13, rotL3/R3, rotL1/R1, rotL7/R7, rotL5/R5, rotL22/R22)`
     and ARBITRARY non-invertible shift functions `(sh3, sh7 : W → W)`, the exact 9-step Serpent
     linear transform `serpentLT` has an explicit closed-form two-sided inverse `serpentLTInv`!

2. **Blowfish (Schneier, FSE 1993) 16-Round Key-Whitened Feistel Network**:
   - **Single-Round Exact Bijection (`blowfish_round_bijection`)**:
     over ANY 2-torsion `[AddCommGroup W]`, `bfRound F p (L, R) = (R + F (L + p), L + p)` is an
     exact two-sided bijection with `bfRoundInv F p (L', R') = (R' + p, L' + F R')`.
   - **Arbitrary-Round Whitened Blowfish Exactness (`blowfish_cipher_bijection`)**:
     for ANY list of round keys `ps : List W` and post-whitening pair `(pA, pB : W)`,
     `blowfishDecrypt` and `blowfishEncrypt` are exact two-sided inverses!

3. **GOST 28147-89 / Magma (RFC 5830 / GOST R 34.12-2015) Reversed-Subkey Involution**:
   - **Single-Round Swap Involution (`gost_round_swap_involution`)**:
     `gostSwap (gostRound G k (gostSwap (gostRound G k st))) = st` for ANY `G : W → K → W`!
   - **Full `r`-Round Decryption-by-Reversed-Subkeys (`gost_magma_reversed_keys_exact`)**:
     for ANY subkey schedule `ks : List K` (e.g. Magma's 32-round schedule), running the EXACT
     SAME Feistel circuit with `ks.reverse` flanked by `gostSwap` recovers the plaintext identically!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace SerpentBlowfishGOST

/-! ### Section 1: Serpent (1998) Full 9-Step Linear Transform `LT` -/

/-- Serpent's 9-step linear diffusion layer `LT` over a 2-torsion abelian group `W`. -/
def serpentLT {W : Type*} [AddCommGroup W]
    (rotL13 rotL3 rotL1 rotL7 rotL5 rotL22 sh3 sh7 : W → W)
    (st : W × W × W × W) : W × W × W × W :=
  let (x0, x1, x2, x3) := st
  let a0 := rotL13 x0
  let a2 := rotL3 x2
  let a1 := x1 + a0 + a2
  let a3 := x3 + a2 + sh3 a0
  let b1 := rotL1 a1
  let b3 := rotL7 a3
  let b0 := a0 + b1 + b3
  let b2 := a2 + b3 + sh7 b1
  let c0 := rotL5 b0
  let c2 := rotL22 b2
  (c0, b1, c2, b3)

/-- Exact closed-form inverse `LT⁻¹` of Serpent's 9-step linear diffusion layer. -/
def serpentLTInv {W : Type*} [AddCommGroup W]
    (rotR13 rotR3 rotR1 rotR7 rotR5 rotR22 sh3 sh7 : W → W)
    (st' : W × W × W × W) : W × W × W × W :=
  let (c0, b1, c2, b3) := st'
  let b2 := rotR22 c2
  let b0 := rotR5 c0
  let a2 := b2 + b3 + sh7 b1
  let a0 := b0 + b1 + b3
  let a3 := rotR7 b3
  let a1 := rotR1 b1
  let x3 := a3 + a2 + sh3 a0
  let x1 := a1 + a0 + a2
  let x2 := rotR3 a2
  let x0 := rotR13 a0
  (x0, x1, x2, x3)

private lemma xor_cancel2 {W : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (x y z : W) : (x + y + z) + y + z = x := by
  calc (x + y + z) + y + z = x + (y + y) + (z + z) := by abel
    _ = x + 0 + 0 := by rw [h2 y, h2 z]
    _ = x := by rw [add_zero, add_zero]

/-- **Serpent (1998) Full 9-Step `LT` Exact Two-Sided Bijection**:
    for ANY 2-torsion `[AddCommGroup W]`, mutual-inverse bit rotations, and ARBITRARY
    non-invertible shift functions `sh3, sh7 : W → W`, `serpentLTInv` is a left AND right
    inverse of `serpentLT`! -/
theorem serpent_lt_bijection {W : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (rotL13 rotR13 rotL3 rotR3 rotL1 rotR1 rotL7 rotR7 rotL5 rotR5 rotL22 rotR22 sh3 sh7 : W → W)
    (h13 : ∀ x, rotR13 (rotL13 x) = x ∧ rotL13 (rotR13 x) = x)
    (h3 : ∀ x, rotR3 (rotL3 x) = x ∧ rotL3 (rotR3 x) = x)
    (h1 : ∀ x, rotR1 (rotL1 x) = x ∧ rotL1 (rotR1 x) = x)
    (h7 : ∀ x, rotR7 (rotL7 x) = x ∧ rotL7 (rotR7 x) = x)
    (h5 : ∀ x, rotR5 (rotL5 x) = x ∧ rotL5 (rotR5 x) = x)
    (h22 : ∀ x, rotR22 (rotL22 x) = x ∧ rotL22 (rotR22 x) = x)
    (st : W × W × W × W) :
    serpentLTInv rotR13 rotR3 rotR1 rotR7 rotR5 rotR22 sh3 sh7
      (serpentLT rotL13 rotL3 rotL1 rotL7 rotL5 rotL22 sh3 sh7 st) = st ∧
    serpentLT rotL13 rotL3 rotL1 rotL7 rotL5 rotL22 sh3 sh7
      (serpentLTInv rotR13 rotR3 rotR1 rotR7 rotR5 rotR22 sh3 sh7 st) = st := by
  rcases st with ⟨x0, x1, x2, x3⟩
  constructor
  · unfold serpentLT serpentLTInv
    dsimp only
    rw [(h22 _).1, (h5 _).1, xor_cancel2 h2, xor_cancel2 h2, (h7 _).1, (h1 _).1,
        xor_cancel2 h2, xor_cancel2 h2, (h3 _).1, (h13 _).1]
  · unfold serpentLT serpentLTInv
    dsimp only
    rw [(h13 _).2, (h3 _).2, xor_cancel2 h2, xor_cancel2 h2, (h1 _).2, (h7 _).2,
        xor_cancel2 h2, xor_cancel2 h2, (h5 _).2, (h22 _).2]

/-! ### Section 2: Blowfish (Schneier FSE 1993) Key-Whitened Feistel Network -/

/-- One Blowfish round: `L' = R + F (L + p)`, `R' = L + p` in a 2-torsion `[AddCommGroup W]`. -/
def bfRound {W : Type*} [AddCommGroup W] (F : W → W) (p : W) (st : W × W) : W × W :=
  (st.2 + F (st.1 + p), st.1 + p)

/-- Closed-form inverse of one Blowfish round. -/
def bfRoundInv {W : Type*} [AddCommGroup W] (F : W → W) (p : W) (st' : W × W) : W × W :=
  (st'.2 + p, st'.1 + F st'.2)

/-- **Blowfish Single-Round Exact Two-Sided Bijection**:
    in any 2-torsion `[AddCommGroup W]`, `bfRoundInv` is a two-sided inverse of `bfRound`. -/
theorem blowfish_round_bijection {W : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (F : W → W) (p : W) (st : W × W) :
    bfRoundInv F p (bfRound F p st) = st ∧ bfRound F p (bfRoundInv F p st) = st := by
  rcases st with ⟨L, R⟩
  constructor
  · unfold bfRound bfRoundInv; dsimp only
    rw [add_assoc L p p, h2 p, add_zero, add_assoc R, h2, add_zero]
  · unfold bfRound bfRoundInv; dsimp only
    rw [add_assoc R p p, h2 p, add_zero, add_assoc L, h2, add_zero]

/-- Multi-round Blowfish round cascade. -/
def bfRounds {W : Type*} [AddCommGroup W] (F : W → W) : List W → W × W → W × W
  | [], st => st
  | p :: ps, st => bfRounds F ps (bfRound F p st)

/-- Inverse multi-round Blowfish cascade. -/
def bfRoundsInv {W : Type*} [AddCommGroup W] (F : W → W) : List W → W × W → W × W
  | [], st => st
  | p :: ps, st => bfRoundInv F p (bfRoundsInv F ps st)

/-- **Blowfish Arbitrary-Round (`r`-Round) Key-Whitened Cipher Exact Bijection**:
    for ANY round-key list `ps : List W` and post-whitening pair `(pA, pB : W)`,
    Blowfish encryption followed by decryption (and vice versa) is the EXACT identity! -/
theorem blowfish_cipher_bijection {W : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (F : W → W) (pA pB : W) :
    ∀ (ps : List W) (st : W × W),
      let enc := fun s : W × W =>
        let (L, R) := bfRounds F ps s
        (R + pA, L + pB)
      let dec := fun s : W × W =>
        bfRoundsInv F ps (s.2 + pB, s.1 + pA)
      dec (enc st) = st ∧ enc (dec st) = st := by
  have hloop : ∀ (ps : List W) (s : W × W),
      bfRoundsInv F ps (bfRounds F ps s) = s ∧ bfRounds F ps (bfRoundsInv F ps s) = s := by
    intro ps
    induction ps with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons p rest ih =>
        intro s
        simp only [bfRounds, bfRoundsInv]
        constructor
        · rw [(ih (bfRound F p s)).1, (blowfish_round_bijection h2 F p s).1]
        · rw [(blowfish_round_bijection h2 F p (bfRoundsInv F rest s)).2, (ih s).2]
  intro ps st
  dsimp only
  constructor
  · have h1 : ((bfRounds F ps st).1 + pB + pB, (bfRounds F ps st).2 + pA + pA) = bfRounds F ps st := by
      ext <;> dsimp only <;> rw [add_assoc, h2, add_zero]
    rw [h1, (hloop ps st).1]
  · rw [(hloop ps (st.2 + pB, st.1 + pA)).2]
    rcases st with ⟨cL, cR⟩
    ext <;> dsimp only <;> rw [add_assoc, h2, add_zero]

/-! ### Section 3: GOST 28147-89 / Magma (RFC 5830) Reversed-Subkey Involution -/

/-- One GOST/Magma Feistel round: `(L, R) ↦ (R, L + G R k)`. -/
def gostRound {W K : Type*} [AddCommGroup W] (G : W → K → W) (k : K) (st : W × W) : W × W :=
  (st.2, st.1 + G st.2 k)

/-- Final half-block swap `(L, R) ↦ (R, L)`. -/
def gostSwap {W : Type*} (st : W × W) : W × W :=
  (st.2, st.1)

/-- Multi-round GOST/Magma cascade over a subkey schedule `ks : List K`. -/
def gostRounds {W K : Type*} [AddCommGroup W] (G : W → K → W) : List K → W × W → W × W
  | [], st => st
  | k :: ks, st => gostRounds G ks (gostRound G k st)

private lemma gostRounds_append {W K : Type*} [AddCommGroup W] (G : W → K → W) :
    ∀ (l1 l2 : List K) (st : W × W),
      gostRounds G (l1 ++ l2) st = gostRounds G l2 (gostRounds G l1 st)
  | [], _, _ => rfl
  | k :: l1, l2, st => by
      simp only [List.cons_append, gostRounds]
      exact gostRounds_append G l1 l2 (gostRound G k st)

/-- **GOST/Magma Single-Round Swap Involution**:
    `gostSwap (gostRound G k (gostSwap (gostRound G k st))) = st`. -/
theorem gost_round_swap_involution {W K : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (G : W → K → W) (k : K) (st : W × W) :
    gostSwap (gostRound G k (gostSwap (gostRound G k st))) = st := by
  rcases st with ⟨L, R⟩
  unfold gostSwap gostRound
  dsimp only
  rw [add_assoc L, h2, add_zero]

/-- **GOST 28147-89 / Magma (RFC 5830) `r`-Round Decryption-by-Reversed-Subkeys Theorem**:
    for ANY subkey list `ks : List K` (e.g. Magma's 32-round schedule), running the EXACT SAME
    Feistel network with `ks.reverse` flanked by `gostSwap` recovers the plaintext `st` identically! -/
theorem gost_magma_reversed_keys_exact {W K : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (G : W → K → W) :
    ∀ (ks : List K) (st : W × W),
      gostSwap (gostRounds G ks.reverse (gostSwap (gostRounds G ks st))) = st
  | [], ⟨_, _⟩ => rfl
  | k :: ks, st => by
      simp only [List.reverse_cons, gostRounds]
      rw [gostRounds_append G ks.reverse [k]]
      simp only [gostRounds]
      have hmid := gost_magma_reversed_keys_exact h2 G ks (gostRound G k st)
      have hrev : gostRounds G ks.reverse (gostSwap (gostRounds G ks (gostRound G k st))) =
          gostSwap (gostRound G k st) := by
        have := congrArg gostSwap hmid
        have hss : ∀ s : W × W, gostSwap (gostSwap s) = s := fun ⟨_, _⟩ => rfl
        rw [hss] at this
        exact this
      rw [hrev]
      exact gost_round_swap_involution h2 G k st

end SerpentBlowfishGOST
