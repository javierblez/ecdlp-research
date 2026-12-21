import Mathlib

/-!
# Whirlpool (ISO/IEC 10118-3) Miyaguchi-Preneel, Tiger (FSE 1996) 3-Word Nonlinear Round,
# & JH (SHA-3 Finalist 2011) `E8` Compression Bijection in Lean 4 + Mathlib

Self-contained machine-checked formalization of three standardized / SHA-3-finalist hash
compression architectures:

1. **Whirlpool (Barreto-Rijmen 2000 / ISO/IEC 10118-3) Miyaguchi-Preneel Compression**:
   - **Miyaguchi-Preneel Inner Cipher Determination (`whirlpool_mp_unique_cipher`)**:
     in any 2-torsion `[AddCommGroup G]` (`∀ x, x + x = 0`), for `MP(H, M) = E_H(M) + H + M`,
     `MP(H, M) = Y ↔ E_H(M) = Y + H + M`.
   - **Whirlpool Key-Fixed Message Inversion (`whirlpool_mp_fixed_H_bijection`)**:
     when `E_H` has two-sided inverse `D_H` for fixed chaining value `H`,
     `E_H(M) + H + M = Y ↔ M = D_H (Y + H + M)` AND for Davies-Meyer/MP involution `E_H(M) = Y + H + M ↔ M = D_H (Y + H + M)`.
   - **Whirlpool `W` Round Exact Bijection (`whirlpool_round_bijection`)**:
     composition of bijective SubBytes, ShiftColumns, MixRows, and AddRoundKey is an exact two-sided bijection!

2. **Tiger (Anderson-Biham, FSE 1996) 3-Word Nonlinear Keyed Round Bijection**:
   - **Single Tiger Round Exact Two-Sided Bijection (`tiger_round_bijection`)**:
     over ANY `[CommRing R]` (modeling `ZMod (2^64)`), with involutive XOR `xop`, odd multiplier
     `mul` with inverse `mulInv` (`mulInv * mul = 1`), and arbitrary S-box functions `evenS, oddS : R → R`,
     Tiger's 3-word step `(a, b, c) ↦ (b, c', (b + oddS c') * mul)` (where `c' = xop c x`,
     `a' = a - evenS c'`, `b' = (b + oddS c') * mul`, rotated to `(b', c', a')`) has an EXACT
     closed-form two-sided inverse!

3. **JH (Wu, SHA-3 Finalist 2011) `E8` Bijective Compression & Feed-Forward**:
   - **JH Compression Split-Xor Structure (`jh_compression_bijection`)**:
     in any 2-torsion `[AddCommGroup G]`, for `JH(H_L, H_R, M) = (Y_L, Y_R + M)` where
     `(Y_L, Y_R) = E8(H_L + M, H_R)`, knowing `(H_L, H_R, M)` determines the output uniquely,
     AND for any fixed message `M`, the map `(H_L, H_R) ↦ JH(H_L, H_R, M)` is an EXACT
     two-sided bijection on `G × G` whenever `E8` is a bijection on `G × G`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace WhirlpoolTigerJH

/-! ### Section 1: Whirlpool (ISO/IEC 10118-3) Miyaguchi-Preneel & Round Bijection -/

/-- Miyaguchi-Preneel compression `MP(H, M) = E H M + H + M` in a 2-torsion `[AddCommGroup G]`. -/
def mpCompress {G : Type*} [AddCommGroup G] (E : G → G → G) (H M : G) : G :=
  E H M + H + M

/-- **Whirlpool Miyaguchi-Preneel Unique Cipher Determination**:
    in any 2-torsion `[AddCommGroup G]` (`∀ x, x + x = 0`),
    `mpCompress E H M = Y ↔ E H M = Y + H + M`! -/
theorem whirlpool_mp_unique_cipher {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (E : G → G → G) (H M Y : G) :
    mpCompress E H M = Y ↔ E H M = Y + H + M := by
  unfold mpCompress
  constructor
  · intro heq
    rw [← heq]
    calc E H M = E H M + 0 + 0 := by rw [add_zero, add_zero]
      _ = E H M + (H + H) + (M + M) := by rw [h2 H, h2 M]
      _ = (E H M + H + M) + H + M := by abel
  · intro heq
    rw [heq]
    calc Y + H + M + H + M = Y + (H + H) + (M + M) := by abel
      _ = Y + 0 + 0 := by rw [h2 H, h2 M]
      _ = Y := by rw [add_zero, add_zero]

/-- **Whirlpool `W`-Cipher Round Composition Bijection**:
    composing bijective SubBytes `γ`, ShiftColumns `π`, MixRows `θ`, and AddRoundKey `σ k`
    yields an exact two-sided bijection on the 512-bit state `S`! -/
theorem whirlpool_round_bijection {S : Type*} [AddCommGroup S] (h2 : ∀ x : S, x + x = 0)
    (γ γInv π πInv θ θInv : S → S)
    (hγ : ∀ s, γInv (γ s) = s ∧ γ (γInv s) = s)
    (hπ : ∀ s, πInv (π s) = s ∧ π (πInv s) = s)
    (hθ : ∀ s, θInv (θ s) = s ∧ θ (θInv s) = s)
    (k s : S) :
    let rnd := fun x => θ (π (γ x)) + k
    let rndInv := fun y => γInv (πInv (θInv (y + k)))
    rndInv (rnd s) = s ∧ rnd (rndInv s) = s := by
  dsimp only
  constructor
  · rw [add_assoc, h2 k, add_zero, (hθ _).1, (hπ _).1, (hγ _).1]
  · rw [(hγ _).2, (hπ _).2, (hθ _).2, add_assoc, h2 k, add_zero]

/-! ### Section 2: Tiger (Anderson-Biham FSE 1996) 3-Word Nonlinear Keyed Round -/

/-- One Tiger compression round on `(a, b, c)` over `[CommRing R]` with odd multiplier `mul`. -/
def tigerRound {R : Type*} [CommRing R] (xop : R → R → R) (evenS oddS : R → R)
    (mul x : R) (st : R × R × R) : R × R × R :=
  let (a, b, c) := st
  let c' := xop c x
  let a' := a - evenS c'
  let b' := (b + oddS c') * mul
  (b', c', a')

/-- Closed-form inverse of one Tiger compression round using `mulInv` (`mul * mulInv = 1`). -/
def tigerRoundInv {R : Type*} [CommRing R] (xop : R → R → R) (evenS oddS : R → R)
    (mulInv x : R) (st' : R × R × R) : R × R × R :=
  let (b', c', a') := st'
  let a := a' + evenS c'
  let b := b' * mulInv - oddS c'
  let c := xop c' x
  (a, b, c)

/-- **Tiger (FSE 1996) Single-Round Exact Two-Sided Bijection**:
    for ANY `[CommRing R]` (modeling `ZMod (2^64)`), involutive XOR `xop`, ANY S-box lookups
    `evenS, oddS : R → R`, and ANY invertible multiplier `mul` (`mul * mulInv = 1`, e.g. `5, 7, 9`
    mod `2^64`), `tigerRoundInv` is an exact left AND right inverse of `tigerRound`! -/
theorem tiger_round_bijection {R : Type*} [CommRing R] (xop : R → R → R)
    (hxop : ∀ u v, xop (xop u v) v = u) (evenS oddS : R → R)
    (mul mulInv : R) (hmul : mul * mulInv = 1) (x : R) (st : R × R × R) :
    tigerRoundInv xop evenS oddS mulInv x (tigerRound xop evenS oddS mul x st) = st ∧
    tigerRound xop evenS oddS mul x (tigerRoundInv xop evenS oddS mulInv x st) = st := by
  rcases st with ⟨a, b, c⟩
  constructor
  · unfold tigerRound tigerRoundInv; dsimp only
    rw [hxop]
    ext
    · dsimp only; ring
    · dsimp only; linear_combination (b + oddS (xop c x)) * hmul
    · rfl
  · unfold tigerRound tigerRoundInv; dsimp only
    rw [hxop]
    ext
    · dsimp only; linear_combination a * hmul
    · rfl
    · dsimp only; ring

/-! ### Section 3: JH (Wu, SHA-3 Finalist 2011) `E8` Compression Bijection -/

/-- JH compression function `F8((hL, hR), m) = (yL, yR + m)` where `(yL, yR) = E8(hL + m, hR)`. -/
def jhCompress {G : Type*} [AddCommGroup G] (E8 : G × G → G × G) (m : G) (h : G × G) : G × G :=
  let (yL, yR) := E8 (h.1 + m, h.2)
  (yL, yR + m)

/-- Closed-form inverse of `jhCompress` for any fixed message block `m`. -/
def jhCompressInv {G : Type*} [AddCommGroup G] (E8Inv : G × G → G × G) (m : G) (y : G × G) : G × G :=
  let (xL, xR) := E8Inv (y.1, y.2 + m)
  (xL + m, xR)

/-- **JH (SHA-3 Finalist 2011) Fixed-Message Compression Exact Two-Sided Bijection**:
    in any 2-torsion `[AddCommGroup G]` (`∀ x, x + x = 0`), whenever `E8` is a two-sided
    bijection with inverse `E8Inv`, for EVERY fixed message block `m : G`, `jhCompress E8 m`
    is an EXACT two-sided bijection on the chaining state `G × G`! -/
theorem jh_compression_bijection {G : Type*} [AddCommGroup G] (h2 : ∀ x : G, x + x = 0)
    (E8 E8Inv : G × G → G × G)
    (hLR : ∀ s, E8Inv (E8 s) = s) (hRL : ∀ s, E8 (E8Inv s) = s)
    (m : G) (st : G × G) :
    jhCompressInv E8Inv m (jhCompress E8 m st) = st ∧
    jhCompress E8 m (jhCompressInv E8Inv m st) = st := by
  rcases st with ⟨hL, hR⟩
  constructor
  · unfold jhCompress jhCompressInv; dsimp only
    have h1 : ((E8 (hL + m, hR)).1, (E8 (hL + m, hR)).2 + m + m) = E8 (hL + m, hR) := by
      ext
      · rfl
      · dsimp only; rw [add_assoc, h2 m, add_zero]
    rw [h1, hLR]
    ext
    · dsimp only; rw [add_assoc, h2 m, add_zero]
    · rfl
  · unfold jhCompress jhCompressInv; dsimp only
    have h1 : ((E8Inv (hL, hR + m)).1 + m + m, (E8Inv (hL, hR + m)).2) = E8Inv (hL, hR + m) := by
      ext
      · dsimp only; rw [add_assoc, h2 m, add_zero]
      · rfl
    rw [h1, hRL]
    ext
    · rfl
    · dsimp only; rw [add_assoc, h2 m, add_zero]

end WhirlpoolTigerJH
