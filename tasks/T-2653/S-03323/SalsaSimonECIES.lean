import Mathlib

/-!
# Salsa20 (Bernstein 2005) ARX Quarter-Round, NSA Simon (2013) Feistel-AND Cipher, &
# ECIES / HPKE (IEEE 1363a / RFC 9180) Hybrid KEM-DEM Composition in Lean 4 + Mathlib

Self-contained machine-checked formalization of two iconic lightweight/stream ciphers and
hybrid elliptic-curve public-key encryption:

1. **Salsa20 (eSTREAM Finalist, Bernstein 2005) ARX Quarter-Round**:
   - **Exact Two-Sided Bijection (`salsa20_qr_bijective`)**: over ANY `[AddCommGroup W]` with
     self-inverse `xor` (`∀ x y, xor (xor x y) y = x`) and ANY arbitrary (not even invertible!)
     rotation/mix functions `r7, r9, r13, r18 : W → W`, applying the 4 Salsa20 ARX updates in
     reverse order is an EXACT two-sided inverse!

2. **NSA Simon (2013) Feistel-AND-Rotate Block Cipher**:
   - **Single-Round Exact Bijection (`simon_round_bijective`)** over ANY characteristic-2 ring `W`
     for ANY arbitrary nonlinear round map `simonF x = andOp (r1 x) (r8 x) + r2 x` and round key `k`.
   - **Multi-Round Simon Network Bijection (`simon_nround_bijective`)**: for ANY key schedule
     list `ks : List W` of arbitrary round count!

3. **ECIES (SEC 1 / IEEE 1363a) & HPKE (RFC 9180) Hybrid KEM-DEM Composition**:
   - **Exact Diffie-Hellman Shared-Secret Agreement (`ecies_dh_agreement`)**: in any additive
     abelian group `G`, `d • (r • P) = r • (d • P)` for all scalars `d, r : ℕ`.
   - **End-to-End ECIES / HPKE Decryption & MAC Verification Completeness
     (`ecies_kem_dem_exact`)**: encapsulating with recipient public key `Q = d • P`, deriving
     `(kEnc, kMac) = kdf (r • Q)`, encrypting `ct = pt + demMask kEnc`, and authenticating
     `tag = mac kMac ct`, the recipient decapsulating `Z' = d • (r • P)` recovers the EXACT
     plaintext `pt` AND computes the IDENTICAL authentication tag `tag`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace SalsaSimonECIES

/-! ### Section 1: Salsa20 (Bernstein 2005) Quarter-Round Exact Bijection -/

/-- Full 4-step Salsa20 Quarter-Round `QR(y0, y1, y2, y3)` with rotations `r7, r9, r13, r18`. -/
def salsa20QR {W : Type*} [Add W] (xor : W → W → W) (r7 r9 r13 r18 : W → W)
    (st : W × W × W × W) : W × W × W × W :=
  let (y0, y1, y2, y3) := st
  let z1 := xor y1 (r7  (y0 + y3))
  let z2 := xor y2 (r9  (z1 + y0))
  let z3 := xor y3 (r13 (z2 + z1))
  let z0 := xor y0 (r18 (z3 + z2))
  (z0, z1, z2, z3)

/-- Exact inverse of Salsa20 Quarter-Round (requires NO inverse rotations!). -/
def salsa20QRInv {W : Type*} [Add W] (xor : W → W → W) (r7 r9 r13 r18 : W → W)
    (st : W × W × W × W) : W × W × W × W :=
  let (z0, z1, z2, z3) := st
  let y0 := xor z0 (r18 (z3 + z2))
  let y3 := xor z3 (r13 (z2 + z1))
  let y2 := xor z2 (r9  (z1 + y0))
  let y1 := xor z1 (r7  (y0 + y3))
  (y0, y1, y2, y3)

/-- **Salsa20 (2005) Quarter-Round Exact Two-Sided Bijection**:
    for ANY self-inverse `xor` (`∀ x y, xor (xor x y) y = x`) and ANY arbitrary functions
    `r7, r9, r13, r18 : W → W`, `salsa20QRInv` and `salsa20QR` are exact two-sided inverses! -/
theorem salsa20_qr_bijective {W : Type*} [Add W]
    (xor : W → W → W) (hxor : ∀ x y, xor (xor x y) y = x)
    (r7 r9 r13 r18 : W → W) (st : W × W × W × W) :
    salsa20QRInv xor r7 r9 r13 r18 (salsa20QR xor r7 r9 r13 r18 st) = st ∧
    salsa20QR xor r7 r9 r13 r18 (salsa20QRInv xor r7 r9 r13 r18 st) = st := by
  rcases st with ⟨a, b, c, d⟩
  constructor
  · dsimp only [salsa20QR, salsa20QRInv]
    simp only [hxor]
  · dsimp only [salsa20QR, salsa20QRInv]
    simp only [hxor]

/-! ### Section 2: NSA Simon (2013) Feistel-AND-Rotate Cipher -/

/-- NSA Simon nonlinear Feistel function `f(x) = (r1(x) & r8(x)) ⊕ r2(x)`. -/
def simonF {W : Type*} [Add W] (andOp : W → W → W) (r1 r8 r2 : W → W) (x : W) : W :=
  andOp (r1 x) (r8 x) + r2 x

/-- One NSA Simon encryption round with round key `k`: `(x, y) ↦ (y + f(x) + k, x)`. -/
def simonRound {W : Type*} [Add W] (f : W → W) (k : W) (p : W × W) : W × W :=
  (p.2 + f p.1 + k, p.1)

/-- Exact inverse of one NSA Simon round: `(x', y') ↦ (y', x' + f(y') + k)`. -/
def simonRoundInv {W : Type*} [Add W] (f : W → W) (k : W) (p : W × W) : W × W :=
  (p.2, p.1 + f p.2 + k)

/-- **NSA Simon Single-Round Exact Two-Sided Bijection**:
    over ANY characteristic-2 ring `W` (`∀ x, x + x = 0`) and ANY arbitrary round function `f`
    (in particular `simonF andOp r1 r8 r2`), `simonRound f k` and `simonRoundInv f k` are exact
    two-sided inverses! -/
theorem simon_round_bijective {W : Type*} [CommRing W]
    (hchar2 : ∀ x : W, x + x = 0) (f : W → W) (k : W) (p q : W × W) :
    simonRoundInv f k (simonRound f k p) = p ∧
    simonRound f k (simonRoundInv f k q) = q := by
  have hcancel : ∀ a b c : W, a + b + c + b + c = a := fun a b c => by
    calc a + b + c + b + c = a + (b + b) + (c + c) := by ring
      _ = a := by rw [hchar2 b, hchar2 c, add_zero, add_zero]
  constructor
  · rcases p with ⟨x, y⟩
    dsimp only [simonRound, simonRoundInv]
    rw [hcancel y (f x) k]
  · rcases q with ⟨x', y'⟩
    dsimp only [simonRound, simonRoundInv]
    rw [hcancel x' (f y') k]

/-- Multi-round NSA Simon block cipher over an arbitrary key schedule `ks : List W`. -/
def simonCipher {W : Type*} [Add W] (f : W → W) : List W → W × W → W × W
  | [], p => p
  | k :: ks, p => simonCipher f ks (simonRound f k p)

/-- Exact inverse of multi-round NSA Simon block cipher. -/
def simonCipherInv {W : Type*} [Add W] (f : W → W) : List W → W × W → W × W
  | [], p => p
  | k :: ks, p => simonRoundInv f k (simonCipherInv f ks p)

/-- **Multi-Round NSA Simon Cipher Exact Two-Sided Bijection**:
    for ANY key schedule `ks : List W` and ANY `f = simonF andOp r1 r8 r2`,
    `simonCipher f ks` and `simonCipherInv f ks` are exact two-sided inverses! -/
theorem simon_nround_bijective {W : Type*} [CommRing W]
    (hchar2 : ∀ x : W, x + x = 0) (andOp : W → W → W) (r1 r8 r2 : W → W) (ks : List W) :
    let f := simonF andOp r1 r8 r2
    (∀ p, simonCipherInv f ks (simonCipher f ks p) = p) ∧
    (∀ q, simonCipher f ks (simonCipherInv f ks q) = q) := by
  intro f
  induction ks with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons k ks ih =>
    constructor
    · intro p
      simp only [simonCipher, simonCipherInv, ih.1]
      exact (simon_round_bijective hchar2 f k p p).1
    · intro q
      simp only [simonCipher, simonCipherInv]
      rw [(simon_round_bijective hchar2 f k (simonCipherInv f ks q) (simonCipherInv f ks q)).2, ih.2]

/-! ### Section 3: ECIES (SEC 1 / IEEE 1363a) & HPKE (RFC 9180) KEM-DEM Composition -/

/-- **Elliptic-Curve Diffie-Hellman Agreement**: in any additive abelian group `G`,
    `d • (r • P) = r • (d • P)` for all scalars `d, r : ℕ`. -/
theorem ecies_dh_agreement {G : Type*} [AddCommGroup G] (P : G) (d r : ℕ) :
    d • (r • P) = r • (d • P) := by
  rw [← mul_nsmul, ← mul_nsmul, mul_comm]

/-- **ECIES / HPKE End-to-End KEM-DEM Decryption & MAC Tag Consistency**:
    encapsulating under recipient public key `Q = d • P` with ephemeral scalar `r` (`R = r • P`),
    deriving `(kEnc, kMac) = kdf (r • Q)`, encrypting `ct = pt + demMask kEnc`, and authenticating
    `tag = mac kMac ct`: the recipient decapsulating `Z' = d • R` recovers `pt` EXACTLY AND
    verifies the IDENTICAL authentication tag `tag`! -/
theorem ecies_kem_dem_exact {G K M T : Type*} [AddCommGroup G] [CommRing M]
    (hchar2 : ∀ x : M, x + x = 0)
    (kdf : G → K × K) (demMask : K → M) (mac : K → M → T)
    (P : G) (d r : ℕ) (pt : M) :
    let Q : G := d • P
    let R : G := r • P
    let keysEnc := kdf (r • Q)
    let ct : M := pt + demMask keysEnc.1
    let tag : T := mac keysEnc.2 ct
    let keysDec := kdf (d • R)
    ct + demMask keysDec.1 = pt ∧ mac keysDec.2 ct = tag := by
  intro Q R keysEnc ct tag keysDec
  have hkeys : keysDec = keysEnc := by
    dsimp only [keysDec, keysEnc, Q, R]
    rw [ecies_dh_agreement P d r]
  refine ⟨?_, by rw [hkeys]⟩
  rw [hkeys]
  dsimp only [ct]
  calc pt + demMask keysEnc.1 + demMask keysEnc.1
      = pt + (demMask keysEnc.1 + demMask keysEnc.1) := by ring
    _ = pt := by rw [hchar2, add_zero]

end SalsaSimonECIES
