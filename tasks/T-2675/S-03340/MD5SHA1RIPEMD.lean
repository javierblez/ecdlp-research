import Mathlib

/-!
# MD5 (RFC 1321), SHA-1 (FIPS 180-4), & RIPEMD-160 (FSE 1996) Boolean Properties
# & Compression-Step Bijections in Lean 4 + Mathlib

Self-contained machine-checked formalization of the three classic MD4-family cryptographic
hash compression step functions and Boolean nonlinearities:

1. **MD5 (Rivest, RFC 1321) 4-Round Nonlinear Functions & 4-Word Step Bijection**:
   - **Boolean Nonlinearity Identities (`md5_bool_identities`)**:
     - `md5F x y z = (x ∧ y) ∨ (¬x ∧ z) = z ⊕ (x ∧ (y ⊕ z))` (exact `x`-selector),
     - `md5G x y z = (x ∧ z) ∨ (y ∧ ¬z) = y ⊕ (z ∧ (x ⊕ y))` (exact `z`-selector),
     - `md5H x y z = x ⊕ y ⊕ z` (symmetric parity),
     - `md5I x y z = y ⊕ (x ∨ ¬z)` satisfies exact `y`-balancedness `md5I x (!y) z = !(md5I x y z)`!
   - **MD5 Compression Step Two-Sided Bijection (`md5_step_bijection`)**:
     over ANY `[CommRing R]` (modeling `ZMod (2^32)`) with mutual-inverse rotations `(rotL, rotR)`,
     `(a, b, c, d) ↦ (d, b + rotL (a + f b c d + tk), b, c)` has exact closed-form two-sided inverse!

2. **SHA-1 (FIPS 180-4) 5-Word Compression Step Bijection**:
   - **SHA-1 Step Two-Sided Bijection (`sha1_step_bijection`)**:
     over ANY `[CommRing R]` with `rotL5` and mutual-inverse `(rotL30, rotR30)`,
     `(a, b, c, d, e) ↦ (rotL5 a + f b c d + e + kw, a, rotL30 b, c, d)` has exact closed-form
     two-sided inverse WITHOUT ever inverting `rotL5`!

3. **RIPEMD-160 (Dobbertin-Bosselaers-Preneel, FSE 1996) Dual-Line Step Bijection**:
   - **RIPEMD-160 Step Two-Sided Bijection (`ripemd160_step_bijection`)**:
     over ANY `[CommRing R]` with mutual-inverse `(rotL_s, rotR_s)` and `(rotL10, rotR10)`,
     `(a, b, c, d, e) ↦ (e, rotL_s (a + f b c d + xk) + e, b, rotL10 c, d)` is an exact
     two-sided bijection!
   - **RIPEMD-160 Dual-Line Feed-Forward Bijection (`ripemd160_dual_step_bijection`)**:
     running left and right compression lines in parallel preserves exact product bijectivity!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace MD5SHA1RIPEMD

/-! ### Section 1: MD5 (RFC 1321) Boolean Functions & 4-Word Compression Step -/

/-- MD5 Round-1 Boolean function `F(x, y, z) = (x ∧ y) ∨ (¬x ∧ z)`. -/
def md5F (x y z : Bool) : Bool := (x && y) || ((!x) && z)

/-- MD5 Round-2 Boolean function `G(x, y, z) = (x ∧ z) ∨ (y ∧ ¬z)`. -/
def md5G (x y z : Bool) : Bool := (x && z) || (y && (!z))

/-- MD5 Round-3 Boolean function `H(x, y, z) = x ⊕ y ⊕ z`. -/
def md5H (x y z : Bool) : Bool := xor (xor x y) z

/-- MD5 Round-4 Boolean function `I(x, y, z) = y ⊕ (x ∨ ¬z)`. -/
def md5I (x y z : Bool) : Bool := xor y (x || (!z))

/-- **MD5 (RFC 1321) 4-Round Boolean Algebraic & Balancedness Identities**:
    `F` and `G` admit exact 3-gate XOR optimizations, `H` is fully symmetric, and `I` flips
    output whenever `y` flips (proving exact 50/50 balancedness for every `(x, z)`). -/
theorem md5_bool_identities (x y z : Bool) :
    md5F x y z = xor z (x && xor y z) ∧
    md5G x y z = xor y (z && xor x y) ∧
    md5H x y z = md5H y x z ∧
    md5I x (!y) z = !(md5I x y z) := by
  cases x <;> cases y <;> cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- One MD5 compression step `(a, b, c, d) ↦ (d, b + rotL (a + f b c d + tk), b, c)`. -/
def md5Step {R : Type*} [CommRing R] (f : R → R → R → R) (rotL : R → R) (tk : R)
    (st : R × R × R × R) : R × R × R × R :=
  let (a, b, c, d) := st
  (d, b + rotL (a + f b c d + tk), b, c)

/-- Closed-form inverse of one MD5 compression step. -/
def md5StepInv {R : Type*} [CommRing R] (f : R → R → R → R) (rotR : R → R) (tk : R)
    (st' : R × R × R × R) : R × R × R × R :=
  let (a', b', c', d') := st'
  (rotR (b' - c') - f c' d' a' - tk, c', d', a')

/-- **MD5 Single Compression Step Exact Two-Sided Bijection**:
    over ANY `[CommRing R]` (modeling `ZMod (2^32)`), `md5StepInv` is a left AND right inverse
    of `md5Step`! -/
theorem md5_step_bijection {R : Type*} [CommRing R] (f : R → R → R → R)
    (rotL rotR : R → R) (hRL : ∀ x, rotR (rotL x) = x) (hLR : ∀ x, rotL (rotR x) = x)
    (tk : R) (st : R × R × R × R) :
    md5StepInv f rotR tk (md5Step f rotL tk st) = st ∧
    md5Step f rotL tk (md5StepInv f rotR tk st) = st := by
  rcases st with ⟨a, b, c, d⟩
  constructor
  · unfold md5Step md5StepInv; dsimp only
    rw [add_sub_cancel_left, hRL]
    ext <;> dsimp only <;> ring
  · unfold md5Step md5StepInv; dsimp only
    have h1 : rotR (b - c) - f c d a - tk + f c d a + tk = rotR (b - c) := by ring
    rw [h1, hLR]
    ext <;> dsimp only <;> ring

/-! ### Section 2: SHA-1 (FIPS 180-4) 5-Word Compression Step Bijection -/

/-- One SHA-1 compression step `(a, b, c, d, e) ↦ (rotL5 a + f b c d + e + kw, a, rotL30 b, c, d)`. -/
def sha1Step {R : Type*} [CommRing R] (f : R → R → R → R) (rotL5 rotL30 : R → R) (kw : R)
    (st : R × R × R × R × R) : R × R × R × R × R :=
  let (a, b, c, d, e) := st
  (rotL5 a + f b c d + e + kw, a, rotL30 b, c, d)

/-- Closed-form inverse of one SHA-1 step (note: `rotL5` does NOT even need an inverse!). -/
def sha1StepInv {R : Type*} [CommRing R] (f : R → R → R → R) (rotL5 rotR30 : R → R) (kw : R)
    (st' : R × R × R × R × R) : R × R × R × R × R :=
  let (a', b', c', d', e') := st'
  let b := rotR30 c'
  (b', b, d', e', a' - rotL5 b' - f b d' e' - kw)

/-- **SHA-1 Single Compression Step Exact Two-Sided Bijection**:
    over ANY `[CommRing R]`, `sha1StepInv` is a left AND right inverse of `sha1Step` for ANY
    function `rotL5` and mutual-inverse `(rotL30, rotR30)`! -/
theorem sha1_step_bijection {R : Type*} [CommRing R] (f : R → R → R → R)
    (rotL5 rotL30 rotR30 : R → R)
    (hRL30 : ∀ x, rotR30 (rotL30 x) = x) (hLR30 : ∀ x, rotL30 (rotR30 x) = x)
    (kw : R) (st : R × R × R × R × R) :
    sha1StepInv f rotL5 rotR30 kw (sha1Step f rotL5 rotL30 kw st) = st ∧
    sha1Step f rotL5 rotL30 kw (sha1StepInv f rotL5 rotR30 kw st) = st := by
  rcases st with ⟨a, b, c, d, e⟩
  constructor
  · unfold sha1Step sha1StepInv; dsimp only
    rw [hRL30]
    ext <;> dsimp only <;> ring
  · unfold sha1Step sha1StepInv; dsimp only
    rw [hLR30]
    ext <;> dsimp only <;> ring

/-! ### Section 3: RIPEMD-160 (FSE 1996) Dual-Line Compression Step Bijection -/

/-- One RIPEMD-160 compression step `(a, b, c, d, e) ↦ (e, rotL_s (a + f b c d + xk) + e, b, rotL10 c, d)`. -/
def ripemdStep {R : Type*} [CommRing R] (f : R → R → R → R) (rotLs rotL10 : R → R) (xk : R)
    (st : R × R × R × R × R) : R × R × R × R × R :=
  let (a, b, c, d, e) := st
  (e, rotLs (a + f b c d + xk) + e, b, rotL10 c, d)

/-- Closed-form inverse of one RIPEMD-160 compression step. -/
def ripemdStepInv {R : Type*} [CommRing R] (f : R → R → R → R) (rotRs rotR10 : R → R) (xk : R)
    (st' : R × R × R × R × R) : R × R × R × R × R :=
  let (a', b', c', d', e') := st'
  let c := rotR10 d'
  (rotRs (b' - a') - f c' c e' - xk, c', c, e', a')

/-- **RIPEMD-160 Single Compression Step Exact Two-Sided Bijection**:
    over ANY `[CommRing R]`, `ripemdStepInv` is a left AND right inverse of `ripemdStep`! -/
theorem ripemd160_step_bijection {R : Type*} [CommRing R] (f : R → R → R → R)
    (rotLs rotRs rotL10 rotR10 : R → R)
    (hRLs : ∀ x, rotRs (rotLs x) = x) (hLRs : ∀ x, rotLs (rotRs x) = x)
    (hRL10 : ∀ x, rotR10 (rotL10 x) = x) (hLR10 : ∀ x, rotL10 (rotR10 x) = x)
    (xk : R) (st : R × R × R × R × R) :
    ripemdStepInv f rotRs rotR10 xk (ripemdStep f rotLs rotL10 xk st) = st ∧
    ripemdStep f rotLs rotL10 xk (ripemdStepInv f rotRs rotR10 xk st) = st := by
  rcases st with ⟨a, b, c, d, e⟩
  constructor
  · unfold ripemdStep ripemdStepInv; dsimp only
    rw [add_sub_cancel_right, hRLs, hRL10]
    ext <;> dsimp only <;> ring
  · unfold ripemdStep ripemdStepInv; dsimp only
    have h1 : rotRs (b - a) - f c (rotR10 d) e - xk + f c (rotR10 d) e + xk = rotRs (b - a) := by ring
    rw [h1, hLRs, hLR10]
    ext <;> dsimp only <;> ring

/-- **RIPEMD-160 Dual-Line Parallel Step Exact Bijection**:
    executing left and right RIPEMD-160 lines simultaneously on `(stL, stR)` is an exact
    two-sided bijection on the 10-word internal state! -/
theorem ripemd160_dual_step_bijection {R : Type*} [CommRing R]
    (fL fR : R → R → R → R)
    (rotLsL rotRsL rotLsR rotRsR rotL10 rotR10 : R → R)
    (hL : ∀ x, rotRsL (rotLsL x) = x ∧ rotLsL (rotRsL x) = x)
    (hR : ∀ x, rotRsR (rotLsR x) = x ∧ rotLsR (rotRsR x) = x)
    (h10 : ∀ x, rotR10 (rotL10 x) = x ∧ rotL10 (rotR10 x) = x)
    (xkL xkR : R) (stL stR : R × R × R × R × R) :
    (ripemdStepInv fL rotRsL rotR10 xkL (ripemdStep fL rotLsL rotL10 xkL stL),
     ripemdStepInv fR rotRsR rotR10 xkR (ripemdStep fR rotLsR rotL10 xkR stR)) = (stL, stR) ∧
    (ripemdStep fL rotLsL rotL10 xkL (ripemdStepInv fL rotRsL rotR10 xkL stL),
     ripemdStep fR rotLsR rotL10 xkR (ripemdStepInv fR rotRsR rotR10 xkR stR)) = (stL, stR) := by
  have h1 := ripemd160_step_bijection fL rotLsL rotRsL rotL10 rotR10
    (fun x => (hL x).1) (fun x => (hL x).2) (fun x => (h10 x).1) (fun x => (h10 x).2) xkL stL
  have h2 := ripemd160_step_bijection fR rotLsR rotRsR rotL10 rotR10
    (fun x => (hR x).1) (fun x => (hR x).2) (fun x => (h10 x).1) (fun x => (h10 x).2) xkR stR
  exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩

end MD5SHA1RIPEMD
