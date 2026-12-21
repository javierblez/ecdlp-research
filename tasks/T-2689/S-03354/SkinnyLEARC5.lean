import Mathlib

/-!
# SKINNY (CRYPTO 2016) Binary MixColumns `M` & Inverse, LEA (ISO/IEC 29192-2) 4-Word ARX,
# & RC5 (Rivest FSE 1994) Data-Dependent ARX Bijection in Lean 4 + Mathlib

Self-contained machine-checked formalization of three lightweight & standardized block ciphers:

1. **SKINNY (Beierle-Jean-Kölbl-Leander-Moradi-Peyrin-Sasaki-Sasdrich-Sim, CRYPTO 2016)**:
   - **Exact `4×4` Binary MixColumns Bijection (`skinny_mixcolumns_bijection`)**:
     over ANY 2-torsion `[AddCommGroup W]` (`∀ x, x + x = 0`), SKINNY's lightweight binary matrix
     `M = [[1,0,1,1],[1,0,0,0],[0,1,1,0],[1,0,1,0]]` mapping `(r0, r1, r2, r3)` to
     `(r0 + r2 + r3, r0, r1 + r2, r0 + r2)` has EXACT closed-form two-sided inverse
     `M⁻¹(c0, c1, c2, c3) = (c1, c2 + c3 + c1, c3 + c1, c0 + c3)`!
   - **SKINNY Full Tweakey Round Bijection (`skinny_round_bijection`)**:
     composing bijective SubCells, AddConstants+AddRoundTweakey, ShiftRows, and MixColumns
     yields an exact two-sided bijection on 4-row states!

2. **LEA (ISO/IEC 29192-2, Hong et al. WISA 2013) 4-Word ARX Cipher**:
   - **Single-Round 4-Word ARX Bijection (`lea_round_bijection`)**:
     over ANY `[CommRing R]` (modeling `ZMod (2^32)`) with mutual-inverse rotations
     `(rotL9/R9, rotR5/L5, rotR3/L3)` and involutive `xop`, LEA's round
     `(x0, x1, x2, x3) ↦ (rotL9 (xop x0 k0 + xop x1 k1), rotR5 (xop x1 k2 + xop x2 k3), rotR3 (xop x2 k4 + xop x3 k5), x0)`
     has an EXACT closed-form two-sided inverse (recovering `x0`, then `x1`, then `x2`, then `x3`)!

3. **RC5 (Rivest, FSE 1994) Data-Dependent Rotation ARX Cipher**:
   - **Single RC5 Round Bijection (`rc5_round_bijection`)**:
     over ANY `[CommRing R]` with data-dependent mutual-inverse rotations `(rotL, rotR)` and
     involutive `xop`, `(A, B) ↦ (A', B')` where `A' = rotL B (xop A B) + s0`,
     `B' = rotL A' (xop B A') + s1` has exact two-sided inverse `B = xop (rotR A' (B' - s1)) A'`,
     `A = xop (rotR B (A' - s0)) B`!
   - **Arbitrary-Round (`r`-Round) RC5 Exact Encryption/Decryption (`rc5_r_rounds_exact`)**:
     inductive two-sided bijection across ANY list of round-key pairs `rks : List (R × R)`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace SkinnyLEARC5

/-! ### Section 1: SKINNY (CRYPTO 2016) Binary MixColumns `M` & Full Round -/

/-- SKINNY `4×4` binary MixColumns `M = [[1,0,1,1],[1,0,0,0],[0,1,1,0],[1,0,1,0]]`. -/
def skinnyMC {W : Type*} [AddCommGroup W] (st : W × W × W × W) : W × W × W × W :=
  let (r0, r1, r2, r3) := st
  (r0 + r2 + r3, r0, r1 + r2, r0 + r2)

/-- Exact closed-form inverse `M⁻¹` of SKINNY MixColumns. -/
def skinnyMCInv {W : Type*} [AddCommGroup W] (st' : W × W × W × W) : W × W × W × W :=
  let (c0, c1, c2, c3) := st'
  (c1, c2 + c3 + c1, c3 + c1, c0 + c3)

/-- **SKINNY (CRYPTO 2016) `4×4` Binary MixColumns Exact Two-Sided Bijection**:
    over ANY 2-torsion `[AddCommGroup W]` (`∀ x, x + x = 0`), `skinnyMCInv` is an exact
    left AND right inverse of `skinnyMC`! -/
theorem skinny_mixcolumns_bijection {W : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (st : W × W × W × W) :
    skinnyMCInv (skinnyMC st) = st ∧ skinnyMC (skinnyMCInv st) = st := by
  rcases st with ⟨r0, r1, r2, r3⟩
  constructor
  · unfold skinnyMC skinnyMCInv; dsimp only
    have hr1 : r1 + r2 + (r0 + r2) + r0 = r1 := by
      calc r1 + r2 + (r0 + r2) + r0 = r1 + (r2 + r2) + (r0 + r0) := by abel
        _ = r1 := by rw [h2, h2, add_zero, add_zero]
    have hr2 : r0 + r2 + r0 = r2 := by
      calc r0 + r2 + r0 = r2 + (r0 + r0) := by abel
        _ = r2 := by rw [h2, add_zero]
    have hr3 : r0 + r2 + r3 + (r0 + r2) = r3 := by
      calc r0 + r2 + r3 + (r0 + r2) = r3 + (r0 + r0) + (r2 + r2) := by abel
        _ = r3 := by rw [h2, h2, add_zero, add_zero]
    rw [hr1, hr2, hr3]
  · unfold skinnyMC skinnyMCInv; dsimp only
    have hr0 : r1 + (r3 + r1) + (r0 + r3) = r0 := by
      calc r1 + (r3 + r1) + (r0 + r3) = r0 + (r1 + r1) + (r3 + r3) := by abel
        _ = r0 := by rw [h2, h2, add_zero, add_zero]
    have hr2 : r2 + r3 + r1 + (r3 + r1) = r2 := by
      calc r2 + r3 + r1 + (r3 + r1) = r2 + (r3 + r3) + (r1 + r1) := by abel
        _ = r2 := by rw [h2, h2, add_zero, add_zero]
    have hr3 : r1 + (r3 + r1) = r3 := by
      calc r1 + (r3 + r1) = r3 + (r1 + r1) := by abel
        _ = r3 := by rw [h2, add_zero]
    rw [hr0, hr2, hr3]

/-- **SKINNY Full Tweakey Round Bijection**:
    composing bijective SubCells `SC`, AddRoundTweakey `+ tk`, bijective ShiftRows `SR`,
    and `skinnyMC` yields an exact two-sided bijection! -/
theorem skinny_round_bijection {W : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (SC SCInv SR SRInv : W × W × W × W → W × W × W × W)
    (hSC : ∀ s, SCInv (SC s) = s ∧ SC (SCInv s) = s)
    (hSR : ∀ s, SRInv (SR s) = s ∧ SR (SRInv s) = s)
    (tk0 tk1 tk2 tk3 : W) (st : W × W × W × W) :
    let addTK := fun s : W × W × W × W => (s.1 + tk0, s.2.1 + tk1, s.2.2.1 + tk2, s.2.2.2 + tk3)
    let rnd := fun s => skinnyMC (SR (addTK (SC s)))
    let rndInv := fun s => SCInv (addTK (SRInv (skinnyMCInv s)))
    rndInv (rnd st) = st ∧ rnd (rndInv st) = st := by
  have hTK : ∀ s : W × W × W × W,
      ((s.1 + tk0) + tk0, (s.2.1 + tk1) + tk1, (s.2.2.1 + tk2) + tk2, (s.2.2.2 + tk3) + tk3) = s := by
    intro ⟨a, b, c, d⟩
    ext <;> dsimp only <;> rw [add_assoc, h2, add_zero]
  dsimp only
  constructor
  · rw [(skinny_mixcolumns_bijection h2 _).1, (hSR _).1, hTK, (hSC _).1]
  · rw [(hSC _).2, hTK, (hSR _).2, (skinny_mixcolumns_bijection h2 _).2]

/-! ### Section 2: LEA (ISO/IEC 29192-2) 4-Word ARX Cipher -/

/-- One LEA 128-bit ARX round over `[CommRing R]` (modeling `ZMod (2^32)`). -/
def leaRound {R : Type*} [CommRing R] (rotL9 rotR5 rotR3 : R → R) (xop : R → R → R)
    (k0 k1 k2 k3 k4 k5 : R) (st : R × R × R × R) : R × R × R × R :=
  let (x0, x1, x2, x3) := st
  (rotL9 (xop x0 k0 + xop x1 k1),
   rotR5 (xop x1 k2 + xop x2 k3),
   rotR3 (xop x2 k4 + xop x3 k5),
   x0)

/-- Closed-form sequential inverse of one LEA round (recovers `x0`, then `x1`, then `x2`, then `x3`). -/
def leaRoundInv {R : Type*} [CommRing R] (rotR9 rotL5 rotL3 : R → R) (xop : R → R → R)
    (k0 k1 k2 k3 k4 k5 : R) (st' : R × R × R × R) : R × R × R × R :=
  let (y0, y1, y2, y3) := st'
  let x0 := y3
  let x1 := xop (rotR9 y0 - xop x0 k0) k1
  let x2 := xop (rotL5 y1 - xop x1 k2) k3
  let x3 := xop (rotL3 y2 - xop x2 k4) k5
  (x0, x1, x2, x3)

/-- **LEA (ISO/IEC 29192-2) Single-Round 4-Word ARX Exact Two-Sided Bijection**:
    over ANY `[CommRing R]`, `leaRoundInv` is an exact left AND right inverse of `leaRound`! -/
theorem lea_round_bijection {R : Type*} [CommRing R]
    (rotL9 rotR9 rotR5 rotL5 rotR3 rotL3 : R → R) (xop : R → R → R)
    (h9 : ∀ x, rotR9 (rotL9 x) = x ∧ rotL9 (rotR9 x) = x)
    (h5 : ∀ x, rotL5 (rotR5 x) = x ∧ rotR5 (rotL5 x) = x)
    (h3 : ∀ x, rotL3 (rotR3 x) = x ∧ rotR3 (rotL3 x) = x)
    (hxop : ∀ a b, xop (xop a b) b = a)
    (k0 k1 k2 k3 k4 k5 : R) (st : R × R × R × R) :
    leaRoundInv rotR9 rotL5 rotL3 xop k0 k1 k2 k3 k4 k5
      (leaRound rotL9 rotR5 rotR3 xop k0 k1 k2 k3 k4 k5 st) = st ∧
    leaRound rotL9 rotR5 rotR3 xop k0 k1 k2 k3 k4 k5
      (leaRoundInv rotR9 rotL5 rotL3 xop k0 k1 k2 k3 k4 k5 st) = st := by
  rcases st with ⟨x0, x1, x2, x3⟩
  constructor
  · unfold leaRound leaRoundInv; dsimp only
    rw [(h9 _).1, add_sub_cancel_left, hxop,
        (h5 _).1, add_sub_cancel_left, hxop,
        (h3 _).1, add_sub_cancel_left, hxop]
  · unfold leaRound leaRoundInv; dsimp only
    rw [hxop, add_sub_cancel, (h9 _).2,
        hxop, add_sub_cancel, (h5 _).2,
        hxop, add_sub_cancel, (h3 _).2]

/-! ### Section 3: RC5 (Rivest FSE 1994) Data-Dependent ARX Cipher -/

/-- One full RC5 round (2 data-dependent ARX half-rounds) over `[CommRing R]`. -/
def rc5Round {R : Type*} [CommRing R] (rotL : R → R → R) (xop : R → R → R)
    (s0 s1 : R) (st : R × R) : R × R :=
  let (A, B) := st
  let A' := rotL B (xop A B) + s0
  let B' := rotL A' (xop B A') + s1
  (A', B')

/-- Closed-form inverse of one RC5 round. -/
def rc5RoundInv {R : Type*} [CommRing R] (rotR : R → R → R) (xop : R → R → R)
    (s0 s1 : R) (st' : R × R) : R × R :=
  let (A', B') := st'
  let B := xop (rotR A' (B' - s1)) A'
  let A := xop (rotR B (A' - s0)) B
  (A, B)

/-- **RC5 (FSE 1994) Single-Round Exact Two-Sided Bijection**:
    over ANY `[CommRing R]` with data-dependent rotations `(rotL, rotR)` and involutive `xop`,
    `rc5RoundInv` is an exact left AND right inverse of `rc5Round`! -/
theorem rc5_round_bijection {R : Type*} [CommRing R]
    (rotL rotR : R → R → R) (xop : R → R → R)
    (hRL : ∀ u x, rotR u (rotL u x) = x) (hLR : ∀ u x, rotL u (rotR u x) = x)
    (hxop : ∀ a b, xop (xop a b) b = a) (s0 s1 : R) (st : R × R) :
    rc5RoundInv rotR xop s0 s1 (rc5Round rotL xop s0 s1 st) = st ∧
    rc5Round rotL xop s0 s1 (rc5RoundInv rotR xop s0 s1 st) = st := by
  rcases st with ⟨A, B⟩
  constructor
  · unfold rc5Round rc5RoundInv; dsimp only
    rw [add_sub_cancel_right, hRL, hxop, add_sub_cancel_right, hRL, hxop]
  · unfold rc5Round rc5RoundInv; dsimp only
    rw [hxop, hLR, sub_add_cancel, hxop, hLR, sub_add_cancel]

/-- Multi-round RC5 encryption over round-key pairs `rks`. -/
def rc5Encrypt {R : Type*} [CommRing R] (rotL : R → R → R) (xop : R → R → R) :
    List (R × R) → R × R → R × R
  | [], st => st
  | (s0, s1) :: rest, st => rc5Encrypt rotL xop rest (rc5Round rotL xop s0 s1 st)

/-- Multi-round RC5 decryption. -/
def rc5Decrypt {R : Type*} [CommRing R] (rotR : R → R → R) (xop : R → R → R) :
    List (R × R) → R × R → R × R
  | [], st => st
  | (s0, s1) :: rest, st => rc5RoundInv rotR xop s0 s1 (rc5Decrypt rotR xop rest st)

/-- **RC5 Arbitrary-Round (`r`-Round) Exact Two-Sided Bijection**:
    for ANY list of round-key pairs `rks` (e.g. RC5-32/12/16), `rc5Decrypt` and `rc5Encrypt`
    are exact two-sided inverses! -/
theorem rc5_r_rounds_exact {R : Type*} [CommRing R]
    (rotL rotR : R → R → R) (xop : R → R → R)
    (hRL : ∀ u x, rotR u (rotL u x) = x) (hLR : ∀ u x, rotL u (rotR u x) = x)
    (hxop : ∀ a b, xop (xop a b) b = a) :
    ∀ (rks : List (R × R)) (st : R × R),
      rc5Decrypt rotR xop rks (rc5Encrypt rotL xop rks st) = st ∧
      rc5Encrypt rotL xop rks (rc5Decrypt rotR xop rks st) = st
  | [], _ => ⟨rfl, rfl⟩
  | (s0, s1) :: rest, st => by
      simp only [rc5Encrypt, rc5Decrypt]
      constructor
      · rw [(rc5_r_rounds_exact rotL rotR xop hRL hLR hxop rest (rc5Round rotL xop s0 s1 st)).1,
            (rc5_round_bijection rotL rotR xop hRL hLR hxop s0 s1 st).1]
      · rw [(rc5_round_bijection rotL rotR xop hRL hLR hxop s0 s1 (rc5Decrypt rotR xop rest st)).2,
            (rc5_r_rounds_exact rotL rotR xop hRL hLR hxop rest st).2]

end SkinnyLEARC5
