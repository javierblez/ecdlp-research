import Mathlib

/-!
# SKIPJACK (FIPS 185) Rule A/B, CLEFIA (ISO/IEC 29192-2) GFN4, &
# NOEKEON (NESSIE 2000) `θ`-Involution Theorem in Lean 4 + Mathlib

Self-contained machine-checked formalization of three standardized / NESSIE block-cipher designs:

1. **SKIPJACK (NSA / FIPS 185, 1998) Rule A & Rule B Unbalanced Feistel Bijections**:
   - **Rule A & Rule B Two-Sided Bijections (`skipjack_ruleA_and_ruleB_bijections`)**:
     over ANY 2-torsion `[AddCommGroup W]` (modeling 16-bit XOR) with bijective 4-round `G`-box
     `(G, GInv)` and round counter `cnt : W`, both Rule A `(w1,w2,w3,w4) ↦ (G w1 + w4 + cnt, G w1, w2, w3)`
     and Rule B `(w1,w2,w3,w4) ↦ (w4, G w1, w1 + w2 + cnt, w3)` are exact two-sided bijections!

2. **CLEFIA (Sony / ISO/IEC 29192-2 / RFC 6114) 4-Branch Generalized Feistel (GFN4)**:
   - **Single GFN4 Round Exact Bijection (`clefia_gfn4_round_bijection`)**:
     for arbitrary non-invertible `F0, F1 : K → W → W`, `(x0,x1,x2,x3) ↦ (x1 + F0 k0 x0, x2, x3 + F1 k1 x2, x0)`
     has exact closed-form two-sided inverse `(y0,y1,y2,y3) ↦ (y3, y0 + F0 k0 y3, y1, y2 + F1 k1 y1)`!
   - **Arbitrary-Round (`r`-Round) CLEFIA GFN4 Bijection (`clefia_r_rounds_exact`)**:
     inductive encryption/decryption exactness across ANY list of round-key pairs `rks : List (K × K)`!

3. **NOEKEON (Daemen-Peeters-Van Assche-Rijmen, NESSIE 2000) `θ`-Diffusion Involution**:
   - **Unkeyed `θ_0` Exact Involution (`noekeon_theta0_involution`)**:
     over ANY 2-torsion `[AddCommGroup W]` and ANY map `L : W → W` (modeling `x ↦ x ⊕ rol8 x ⊕ ror8 x`),
     `noekeonTheta0 L (noekeonTheta0 L st) = st` identically!
   - **Keyed `θ_k` Self-Inverse Theorem (`noekeon_keyed_theta_inverse`)**:
     for ANY additive `L` (`∀ x y, L (x + y) = L x + L y`), the inverse of keyed `θ(k)` is
     LITERALLY **`θ(θ_0(k))`** — proving why NOEKEON uses the EXACT SAME `θ` circuit for encryption
     and decryption!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace SkipjackClefiaNoekeon

/-! ### Section 1: SKIPJACK (FIPS 185) Rule A & Rule B -/

/-- SKIPJACK Rule A step: `(w1, w2, w3, w4) ↦ (G w1 + w4 + cnt, G w1, w2, w3)`. -/
def skipjackRuleA {W : Type*} [AddCommGroup W] (G : W → W) (cnt : W)
    (st : W × W × W × W) : W × W × W × W :=
  let (w1, w2, w3, w4) := st
  let g := G w1
  (g + w4 + cnt, g, w2, w3)

/-- Closed-form inverse of SKIPJACK Rule A. -/
def skipjackRuleAInv {W : Type*} [AddCommGroup W] (GInv : W → W) (cnt : W)
    (st' : W × W × W × W) : W × W × W × W :=
  let (w1', w2', w3', w4') := st'
  (GInv w2', w3', w4', w1' + w2' + cnt)

/-- SKIPJACK Rule B step: `(w1, w2, w3, w4) ↦ (w4, G w1, w1 + w2 + cnt, w3)`. -/
def skipjackRuleB {W : Type*} [AddCommGroup W] (G : W → W) (cnt : W)
    (st : W × W × W × W) : W × W × W × W :=
  let (w1, w2, w3, w4) := st
  (w4, G w1, w1 + w2 + cnt, w3)

/-- Closed-form inverse of SKIPJACK Rule B. -/
def skipjackRuleBInv {W : Type*} [AddCommGroup W] (GInv : W → W) (cnt : W)
    (st' : W × W × W × W) : W × W × W × W :=
  let (w1', w2', w3', w4') := st'
  let w1 := GInv w2'
  (w1, w1 + w3' + cnt, w4', w1')

/-- **SKIPJACK (FIPS 185) Rule A & Rule B Exact Two-Sided Bijections**:
    over ANY 2-torsion `[AddCommGroup W]` with bijective `(G, GInv)`, both Rule A and Rule B
    are exact two-sided bijections! -/
theorem skipjack_ruleA_and_ruleB_bijections {W : Type*} [AddCommGroup W]
    (h2 : ∀ x : W, x + x = 0) (G GInv : W → W)
    (hG : ∀ x, GInv (G x) = x ∧ G (GInv x) = x) (cnt : W) (st : W × W × W × W) :
    (skipjackRuleAInv GInv cnt (skipjackRuleA G cnt st) = st ∧
     skipjackRuleA G cnt (skipjackRuleAInv GInv cnt st) = st) ∧
    (skipjackRuleBInv GInv cnt (skipjackRuleB G cnt st) = st ∧
     skipjackRuleB G cnt (skipjackRuleBInv GInv cnt st) = st) := by
  rcases st with ⟨w1, w2, w3, w4⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold skipjackRuleA skipjackRuleAInv; dsimp only
    rw [(hG w1).1]
    congr 1; congr 1; congr 1
    calc G w1 + w4 + cnt + G w1 + cnt = w4 + (G w1 + G w1) + (cnt + cnt) := by abel
      _ = w4 := by rw [h2, h2, add_zero, add_zero]
  · unfold skipjackRuleA skipjackRuleAInv; dsimp only
    rw [(hG w2).2]
    have h1 : w2 + (w1 + w2 + cnt) + cnt = w1 := by
      calc w2 + (w1 + w2 + cnt) + cnt = w1 + (w2 + w2) + (cnt + cnt) := by abel
        _ = w1 := by rw [h2, h2, add_zero, add_zero]
    rw [h1]
  · unfold skipjackRuleB skipjackRuleBInv; dsimp only
    rw [(hG w1).1]
    have h1 : w1 + (w1 + w2 + cnt) + cnt = w2 := by
      calc w1 + (w1 + w2 + cnt) + cnt = w2 + (w1 + w1) + (cnt + cnt) := by abel
        _ = w2 := by rw [h2, h2, add_zero, add_zero]
    rw [h1]
  · unfold skipjackRuleB skipjackRuleBInv; dsimp only
    rw [(hG w2).2]
    have h1 : GInv w2 + (GInv w2 + w3 + cnt) + cnt = w3 := by
      calc GInv w2 + (GInv w2 + w3 + cnt) + cnt = w3 + (GInv w2 + GInv w2) + (cnt + cnt) := by abel
        _ = w3 := by rw [h2, h2, add_zero, add_zero]
    rw [h1]

/-! ### Section 2: CLEFIA (ISO/IEC 29192-2) 4-Branch Generalized Feistel (GFN4) -/

/-- One CLEFIA 4-branch GFN4 round with dual F-functions `F0, F1`. -/
def clefiaRound {W K : Type*} [AddCommGroup W] (F0 F1 : K → W → W) (k0 k1 : K)
    (st : W × W × W × W) : W × W × W × W :=
  let (x0, x1, x2, x3) := st
  (x1 + F0 k0 x0, x2, x3 + F1 k1 x2, x0)

/-- Closed-form inverse of one CLEFIA GFN4 round. -/
def clefiaRoundInv {W K : Type*} [AddCommGroup W] (F0 F1 : K → W → W) (k0 k1 : K)
    (st' : W × W × W × W) : W × W × W × W :=
  let (y0, y1, y2, y3) := st'
  (y3, y0 + F0 k0 y3, y1, y2 + F1 k1 y1)

/-- **CLEFIA Single GFN4 Round Exact Two-Sided Bijection**:
    for ANY `F0, F1`, `clefiaRoundInv` is an exact left and right inverse of `clefiaRound`. -/
theorem clefia_gfn4_round_bijection {W K : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (F0 F1 : K → W → W) (k0 k1 : K) (st : W × W × W × W) :
    clefiaRoundInv F0 F1 k0 k1 (clefiaRound F0 F1 k0 k1 st) = st ∧
    clefiaRound F0 F1 k0 k1 (clefiaRoundInv F0 F1 k0 k1 st) = st := by
  rcases st with ⟨x0, x1, x2, x3⟩
  constructor
  · unfold clefiaRound clefiaRoundInv; dsimp only
    rw [add_assoc x1, h2, add_zero, add_assoc x3, h2, add_zero]
  · unfold clefiaRound clefiaRoundInv; dsimp only
    rw [add_assoc x0, h2, add_zero, add_assoc x2, h2, add_zero]

/-- Multi-round CLEFIA GFN4 encryption over round-key pairs `rks`. -/
def clefiaEncrypt {W K : Type*} [AddCommGroup W] (F0 F1 : K → W → W) :
    List (K × K) → W × W × W × W → W × W × W × W
  | [], st => st
  | (k0, k1) :: rest, st => clefiaEncrypt F0 F1 rest (clefiaRound F0 F1 k0 k1 st)

/-- Multi-round CLEFIA GFN4 decryption. -/
def clefiaDecrypt {W K : Type*} [AddCommGroup W] (F0 F1 : K → W → W) :
    List (K × K) → W × W × W × W → W × W × W × W
  | [], st => st
  | (k0, k1) :: rest, st => clefiaRoundInv F0 F1 k0 k1 (clefiaDecrypt F0 F1 rest st)

/-- **CLEFIA Arbitrary-Round (`r`-Round) GFN4 Encryption/Decryption Exactness**:
    for ANY round-key schedule `rks` (e.g. 18, 22, or 26 rounds), `clefiaDecrypt` and
    `clefiaEncrypt` are exact two-sided inverses! -/
theorem clefia_r_rounds_exact {W K : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (F0 F1 : K → W → W) :
    ∀ (rks : List (K × K)) (st : W × W × W × W),
      clefiaDecrypt F0 F1 rks (clefiaEncrypt F0 F1 rks st) = st ∧
      clefiaEncrypt F0 F1 rks (clefiaDecrypt F0 F1 rks st) = st
  | [], _ => ⟨rfl, rfl⟩
  | (k0, k1) :: rest, st => by
      simp only [clefiaEncrypt, clefiaDecrypt]
      constructor
      · rw [(clefia_r_rounds_exact h2 F0 F1 rest (clefiaRound F0 F1 k0 k1 st)).1,
            (clefia_gfn4_round_bijection h2 F0 F1 k0 k1 st).1]
      · rw [(clefia_gfn4_round_bijection h2 F0 F1 k0 k1 (clefiaDecrypt F0 F1 rest st)).2,
            (clefia_r_rounds_exact h2 F0 F1 rest st).2]

/-! ### Section 3: NOEKEON (NESSIE 2000) `θ`-Diffusion Self-Inverse Involution -/

/-- Keyed NOEKEON linear mixing layer `θ(k, a)` with arbitrary diffusion map `L : W → W`. -/
def noekeonTheta {W : Type*} [AddCommGroup W] (L : W → W)
    (k a : W × W × W × W) : W × W × W × W :=
  let (k0, k1, k2, k3) := k
  let (a0, a1, a2, a3) := a
  let t1 := L (a0 + a2)
  let b0 := a0 + k0
  let b1 := a1 + t1 + k1
  let b2 := a2 + k2
  let b3 := a3 + t1 + k3
  let t2 := L (b1 + b3)
  (b0 + t2, b1, b2 + t2, b3)

/-- **NOEKEON Unkeyed `θ_0` Exact Involution**:
    for ANY 2-torsion `[AddCommGroup W]` and ANY map `L : W → W` (not even assuming linearity!),
    `noekeonTheta L (0, 0, 0, 0)` is an EXACT involution: **`θ_0 (θ_0 a) = a`**! -/
theorem noekeon_theta0_involution {W : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (L : W → W) (a : W × W × W × W) :
    noekeonTheta L (0, 0, 0, 0) (noekeonTheta L (0, 0, 0, 0) a) = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  unfold noekeonTheta
  simp only [add_zero]
  have h13 : a1 + L (a0 + a2) + (a3 + L (a0 + a2)) = a1 + a3 := by
    calc a1 + L (a0 + a2) + (a3 + L (a0 + a2)) = a1 + a3 + (L (a0 + a2) + L (a0 + a2)) := by abel
      _ = a1 + a3 := by rw [h2, add_zero]
  have h02 : a0 + L (a1 + a3) + (a2 + L (a1 + a3)) = a0 + a2 := by
    calc a0 + L (a1 + a3) + (a2 + L (a1 + a3)) = a0 + a2 + (L (a1 + a3) + L (a1 + a3)) := by abel
      _ = a0 + a2 := by rw [h2, add_zero]
  rw [h13, h02, add_assoc a1, h2, add_zero, add_assoc a3, h2, add_zero,
      add_assoc a0, h2, add_zero, add_assoc a2, h2, add_zero]

/-- **NOEKEON Keyed `θ_k` Self-Inverse Theorem (Daemen-Peeters-Van Assche-Rijmen 2000)**:
    whenever `L` is additive (`∀ x y, L (x + y) = L x + L y`), the EXACT inverse of keyed `θ(k)`
    is **`θ(θ_0(k))`** — proving why NOEKEON decryption reuses the IDENTICAL `θ` circuit! -/
theorem noekeon_keyed_theta_inverse {W : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (L : W → W) (hL : ∀ x y : W, L (x + y) = L x + L y)
    (k a : W × W × W × W) :
    noekeonTheta L (noekeonTheta L (0, 0, 0, 0) k) (noekeonTheta L k a) = a := by
  rcases k with ⟨k0, k1, k2, k3⟩
  rcases a with ⟨a0, a1, a2, a3⟩
  unfold noekeonTheta
  simp only [add_zero]
  have h13_k : k1 + L (k0 + k2) + (k3 + L (k0 + k2)) = k1 + k3 := by
    calc k1 + L (k0 + k2) + (k3 + L (k0 + k2)) = k1 + k3 + (L (k0 + k2) + L (k0 + k2)) := by abel
      _ = k1 + k3 := by rw [h2, add_zero]
  have h13_a : a1 + L (a0 + a2) + k1 + (a3 + L (a0 + a2) + k3) = (a1 + a3) + (k1 + k3) := by
    calc a1 + L (a0 + a2) + k1 + (a3 + L (a0 + a2) + k3)
        = (a1 + a3) + (k1 + k3) + (L (a0 + a2) + L (a0 + a2)) := by abel
      _ = (a1 + a3) + (k1 + k3) := by rw [h2, add_zero]
  have h02_a : a0 + k0 + L ((a1 + a3) + (k1 + k3)) + (a2 + k2 + L ((a1 + a3) + (k1 + k3))) =
      (a0 + a2) + (k0 + k2) := by
    calc a0 + k0 + L ((a1 + a3) + (k1 + k3)) + (a2 + k2 + L ((a1 + a3) + (k1 + k3)))
        = (a0 + a2) + (k0 + k2) + (L ((a1 + a3) + (k1 + k3)) + L ((a1 + a3) + (k1 + k3))) := by abel
      _ = (a0 + a2) + (k0 + k2) := by rw [h2, add_zero]
  rw [h13_k, h13_a, h02_a, hL (a0 + a2) (k0 + k2), hL (a1 + a3) (k1 + k3)]
  have hb1 : a1 + L (a0 + a2) + k1 + (L (a0 + a2) + L (k0 + k2)) + (k1 + L (k0 + k2)) = a1 := by
    calc a1 + L (a0 + a2) + k1 + (L (a0 + a2) + L (k0 + k2)) + (k1 + L (k0 + k2))
        = a1 + (L (a0 + a2) + L (a0 + a2)) + (k1 + k1) + (L (k0 + k2) + L (k0 + k2)) := by abel
      _ = a1 := by rw [h2, h2, h2, add_zero, add_zero, add_zero]
  have hb3 : a3 + L (a0 + a2) + k3 + (L (a0 + a2) + L (k0 + k2)) + (k3 + L (k0 + k2)) = a3 := by
    calc a3 + L (a0 + a2) + k3 + (L (a0 + a2) + L (k0 + k2)) + (k3 + L (k0 + k2))
        = a3 + (L (a0 + a2) + L (a0 + a2)) + (k3 + k3) + (L (k0 + k2) + L (k0 + k2)) := by abel
      _ = a3 := by rw [h2, h2, h2, add_zero, add_zero, add_zero]
  rw [hb1, hb3]
  ext <;> dsimp only
  · calc a0 + k0 + (L (a1 + a3) + L (k1 + k3)) + (k0 + L (k1 + k3)) + L (a1 + a3)
        = a0 + (k0 + k0) + (L (a1 + a3) + L (a1 + a3)) + (L (k1 + k3) + L (k1 + k3)) := by abel
      _ = a0 := by rw [h2, h2, h2, add_zero, add_zero, add_zero]
  · calc a2 + k2 + (L (a1 + a3) + L (k1 + k3)) + (k2 + L (k1 + k3)) + L (a1 + a3)
        = a2 + (k2 + k2) + (L (a1 + a3) + L (a1 + a3)) + (L (k1 + k3) + L (k1 + k3)) := by abel
      _ = a2 := by rw [h2, h2, h2, add_zero, add_zero, add_zero]

end SkipjackClefiaNoekeon
