import Mathlib

/-!
# KASUMI (3GPP UMTS/GSM) `FO`/`FI` Recursive Feistel, FEAL-N (Shimizu-Miyaguchi 1987) Bijection,
# & Homomorphic / Blind ElGamal Protocols in Lean 4 + Mathlib

Self-contained machine-checked formalization of two standardized Feistel cipher families and
algebraic homomorphic/blinding ElGamal protocols:

1. **KASUMI (3GPP TS 35.202 / GSM A5/3) `FI`/`FO` Recursive Feistel & Keyed Rounds**:
   - **KASUMI `FI` 4-Round Unbalanced Feistel Bijection (`kasumi_fi_bijection`)**:
     over ANY 2-torsion `[AddCommGroup L]` and `[AddCommGroup R]` (modeling 9-bit and 7-bit
     sub-blocks under XOR) with arbitrary `S9 : L → L`, `S7 : R → R`, zero-extension `ZE : R → L`,
     truncation `TR : L → R`, and subkeys `(ki1, ki2)`: the 4-round unbalanced `FI` Feistel block
     has an EXACT closed-form two-sided inverse!
   - **KASUMI 8-Round Outer Even/Odd Feistel Bijection (`kasumi_outer_round_bijection`)**:
     for arbitrary `FL` and `FO` functions, both odd rounds `(L, R) ↦ (R + FO (FL L), L)` and
     even rounds `(L, R) ↦ (R + FL (FO L), L)` are exact two-sided bijections!

2. **FEAL-N (Shimizu-Miyaguchi, EUROCRYPT 1987) Whitened Feistel Network**:
   - **Pre/Post-Whitened `r`-Round FEAL-N Exact Bijection (`feal_n_cipher_bijection`)**:
     over ANY 2-torsion `[AddCommGroup W]` with pre-whitening `(k0, k1, k2, k3)` (including the
     classic FEAL cross-XOR `(L0, R0) ↦ (L0 + k0, (R0 + k1) + (L0 + k0))`), `r` Feistel rounds,
     and post-whitening cross-XOR, FEAL-N encryption and decryption are EXACT two-sided inverses!

3. **Homomorphic & Blind ElGamal (ElGamal 1985 / Cramer-Gennaro-Schoenmakers 1997)**:
   - **Multiplicative & Exponential-Additive ElGamal Homomorphism (`elgamal_homomorphic_exact`)**:
     in any `[CommGroup G]` with `h = g ^ x`:
     1. componentwise product `(c1 * c1', c2 * c2')` decrypts to **`m1 * m2`** (multiplicative);
     2. encrypting `g ^ v1` and `g ^ v2` and multiplying ciphertexts decrypts to **`g ^ (v1 + v2)`**
        (exponential-additive e-voting homomorphism)!
   - **Blind ElGamal Decryption Protocol (`elgamal_blind_decryption_exact`)**:
     blinding `(c1, c2)` with random `(u, t)` to `(c1 * g ^ u, c2 * h ^ u * t)` and querying a
     decryption oracle `Dec(c1', c2')` recovers the EXACT plaintext `m` upon multiplying by `t⁻¹`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace KASUMIFEALElGamal

/-! ### Section 1: KASUMI (3GPP TS 35.202) `FI` Unbalanced Feistel & Outer Rounds -/

/-- KASUMI 4-round unbalanced `FI` Feistel network on `(L0 : L, R0 : R)` (modeling 9-bit / 7-bit). -/
def kasumiFI {L R : Type*} [AddCommGroup L] [AddCommGroup R]
    (S9 : L → L) (S7 : R → R) (ZE : R → L) (TR : L → R)
    (ki1 : R) (ki2 : L) (st : L × R) : L × R :=
  let (l0, r0) := st
  let l1 := r0
  let r1 := S9 l0 + ZE r0
  let l2 := r1 + ki2
  let r2 := S7 l1 + TR r1 + ki1
  let l3 := r2
  let r3 := S9 l2 + ZE r2
  let l4 := S7 l3 + TR r3
  (r3, l4)

/-- **KASUMI `FI` Exact Two-Sided Bijection (3GPP TS 35.202)**:
    given bijective S-boxes `(S9, S9Inv)` on `L` (9-bit) and `(S7, S7Inv)` on `R` (7-bit),
    ARBITRARY non-invertible zero-extension `ZE : R → L` and truncation `TR : L → R`, and
    subkeys `(ki1, ki2)`, the FULL 4-round KASUMI `FI` block is an EXACT two-sided bijection! -/
def kasumiFIInvExact {L R : Type*} [AddCommGroup L] [AddCommGroup R]
    (S9Inv : L → L) (S7Inv : R → R) (ZE : R → L) (TR : L → R)
    (ki1 : R) (ki2 : L) (st' : L × R) : L × R :=
  let (r3, l4) := st'
  let l3 := S7Inv (l4 + TR r3)
  let r2 := l3
  let l2 := S9Inv (r3 + ZE r2)
  let r1 := l2 + ki2
  let l1 := S7Inv (r2 + ki1 + TR r1)
  let r0 := l1
  let l0 := S9Inv (r1 + ZE r0)
  (l0, r0)

private lemma xor_cancel_right {G : Type*} [AddCommGroup G] (h2 : ∀ x : G, x + x = 0)
    (a b : G) : a + b + b = a := by
  rw [add_assoc, h2 b, add_zero]

theorem kasumi_fi_bijection {L R : Type*} [AddCommGroup L] [AddCommGroup R]
    (h2L : ∀ x : L, x + x = 0) (h2R : ∀ y : R, y + y = 0)
    (S9 S9Inv : L → L) (S7 S7Inv : R → R) (ZE : R → L) (TR : L → R)
    (hS9 : ∀ x, S9Inv (S9 x) = x ∧ S9 (S9Inv x) = x)
    (hS7 : ∀ y, S7Inv (S7 y) = y ∧ S7 (S7Inv y) = y)
    (ki1 : R) (ki2 : L) (st : L × R) :
    kasumiFIInvExact S9Inv S7Inv ZE TR ki1 ki2 (kasumiFI S9 S7 ZE TR ki1 ki2 st) = st ∧
    kasumiFI S9 S7 ZE TR ki1 ki2 (kasumiFIInvExact S9Inv S7Inv ZE TR ki1 ki2 st) = st := by
  rcases st with ⟨l0, r0⟩
  constructor
  · unfold kasumiFI kasumiFIInvExact; dsimp only
    set r1 := S9 l0 + ZE r0
    set l2 := r1 + ki2
    set r2 := S7 r0 + TR r1 + ki1
    set r3 := S9 l2 + ZE r2
    have h_l3 : S7Inv (S7 r2 + TR r3 + TR r3) = r2 := by
      rw [xor_cancel_right h2R, (hS7 r2).1]
    have h_l2 : S9Inv (r3 + ZE r2) = l2 := by
      dsimp only [r3]; rw [xor_cancel_right h2L, (hS9 l2).1]
    have h_r1 : l2 + ki2 = r1 := xor_cancel_right h2L r1 ki2
    have h_r0 : S7Inv (r2 + ki1 + TR r1) = r0 := by
      dsimp only [r2]; rw [xor_cancel_right h2R, xor_cancel_right h2R, (hS7 r0).1]
    have h_l0 : S9Inv (r1 + ZE r0) = l0 := by
      dsimp only [r1]; rw [xor_cancel_right h2L, (hS9 l0).1]
    rw [h_l3, h_l2, h_r1, h_r0, h_l0]
  · unfold kasumiFI kasumiFIInvExact; dsimp only
    set l3 := S7Inv (r0 + TR l0)
    set l2 := S9Inv (l0 + ZE l3)
    set r1 := l2 + ki2
    set r0' := S7Inv (l3 + ki1 + TR r1)
    set l0' := S9Inv (r1 + ZE r0')
    have h_r1' : S9 l0' + ZE r0' = r1 := by
      dsimp only [l0']; rw [(hS9 _).2, xor_cancel_right h2L]
    have h_l2' : r1 + ki2 = l2 := xor_cancel_right h2L l2 ki2
    have h_r2' : S7 r0' + TR r1 + ki1 = l3 := by
      dsimp only [r0']; rw [(hS7 _).2, xor_cancel_right h2R, xor_cancel_right h2R]
    have h_r3' : S9 l2 + ZE l3 = l0 := by
      dsimp only [l2]; rw [(hS9 _).2, xor_cancel_right h2L]
    have h_l4' : S7 l3 + TR l0 = r0 := by
      dsimp only [l3]; rw [(hS7 _).2, xor_cancel_right h2R]
    rw [h_r1', h_l2', h_r2', h_r3', h_l4']

/-- **KASUMI Outer Even/Odd Feistel Round Exact Bijection**:
    for ANY `FL, FO : W → W`, both odd rounds `(L, R) ↦ (R + FO (FL L), L)` and even rounds
    `(L, R) ↦ (R + FL (FO L), L)` are exact two-sided bijections! -/
theorem kasumi_outer_round_bijection {W : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (G : W → W) (st : W × W) :
    let enc := fun s : W × W => (s.2 + G s.1, s.1)
    let dec := fun s : W × W => (s.2, s.1 + G s.2)
    dec (enc st) = st ∧ enc (dec st) = st := by
  rcases st with ⟨L, R⟩
  dsimp only
  constructor
  · rw [add_assoc R, h2, add_zero]
  · rw [add_assoc L, h2, add_zero]

/-! ### Section 2: FEAL-N (Shimizu-Miyaguchi, EUROCRYPT 1987) Cross-Whitened Feistel -/

/-- FEAL pre-whitening `(L, R) ↦ (L + kL, (R + kR) + (L + kL))`. -/
def fealPre {W : Type*} [AddCommGroup W] (kL kR : W) (st : W × W) : W × W :=
  let L' := st.1 + kL
  (L', st.2 + kR + L')

/-- Closed-form inverse of FEAL pre-whitening. -/
def fealPreInv {W : Type*} [AddCommGroup W] (kL kR : W) (st' : W × W) : W × W :=
  (st'.1 + kL, st'.2 + st'.1 + kR)

/-- FEAL round cascade over arbitrary round keys `rks : List K`. -/
def fealRounds {W K : Type*} [AddCommGroup W] (F : W → K → W) : List K → W × W → W × W
  | [], st => st
  | k :: ks, st => fealRounds F ks (st.2, st.1 + F st.2 k)

/-- Inverse FEAL round cascade. -/
def fealRoundsInv {W K : Type*} [AddCommGroup W] (F : W → K → W) : List K → W × W → W × W
  | [], st => st
  | k :: ks, st =>
      let (L', R') := fealRoundsInv F ks st
      (R' + F L' k, L')

/-- **FEAL-N (EUROCRYPT 1987) Full Cross-Whitened `r`-Round Cipher Exact Bijection**:
    over ANY 2-torsion `[AddCommGroup W]`, with pre-whitening `(k0, k1)`, post-whitening `(k2, k3)`,
    and ANY list of round keys `rks : List K`, FEAL-N encryption and decryption are exact
    two-sided inverses! -/
theorem feal_n_cipher_bijection {W K : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (F : W → K → W) (k0 k1 k2 k3 : W) :
    ∀ (rks : List K) (st : W × W),
      let enc := fun s => fealPre k2 k3 (fealRounds F rks (fealPre k0 k1 s))
      let dec := fun s => fealPreInv k0 k1 (fealRoundsInv F rks (fealPreInv k2 k3 s))
      dec (enc st) = st ∧ enc (dec st) = st := by
  have hpre : ∀ (a b : W) (s : W × W),
      fealPreInv a b (fealPre a b s) = s ∧ fealPre a b (fealPreInv a b s) = s := by
    intro a b ⟨L, R⟩
    constructor
    · unfold fealPre fealPreInv; dsimp only
      ext
      · dsimp only; rw [add_assoc L a a, h2 a, add_zero]
      · dsimp only
        calc R + b + (L + a) + (L + a) + b = R + (b + b) + ((L + a) + (L + a)) := by abel
          _ = R + 0 + 0 := by rw [h2 b, h2 (L + a)]
          _ = R := by rw [add_zero, add_zero]
    · unfold fealPre fealPreInv; dsimp only
      ext
      · dsimp only; rw [add_assoc L a a, h2 a, add_zero]
      · dsimp only
        rw [add_assoc L a a, h2 a, add_zero]
        calc R + L + b + b + L = R + (b + b) + (L + L) := by abel
          _ = R + 0 + 0 := by rw [h2 b, h2 L]
          _ = R := by rw [add_zero, add_zero]
  have hloop : ∀ (rks : List K) (s : W × W),
      fealRoundsInv F rks (fealRounds F rks s) = s ∧
      fealRounds F rks (fealRoundsInv F rks s) = s := by
    intro rks
    induction rks with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons k rest ih =>
        intro ⟨L, R⟩
        simp only [fealRounds, fealRoundsInv]
        constructor
        · rw [(ih (R, L + F R k)).1]
          dsimp only
          rw [add_assoc L, h2, add_zero]
        · have h1 := (ih (L, R)).2
          rcases hdec : fealRoundsInv F rest (L, R) with ⟨u, v⟩
          rw [hdec] at h1
          dsimp only
          rw [add_assoc v, h2, add_zero]
          exact h1
  intro rks st
  dsimp only
  constructor
  · rw [(hpre k2 k3 _).1, (hloop rks _).1, (hpre k0 k1 st).1]
  · rw [(hpre k0 k1 _).2, (hloop rks _).2, (hpre k2 k3 st).2]

/-! ### Section 3: Homomorphic & Blind ElGamal Protocols -/

/-- **Homomorphic ElGamal (Multiplicative & Exponential-Additive)**:
    in ANY `[CommGroup G]` with public key `h = g ^ x`:
    1. multiplying `(g ^ r1, m1 * h ^ r1)` and `(g ^ r2, m2 * h ^ r2)` decrypts to **`m1 * m2`**;
    2. encrypting `g ^ v1` and `g ^ v2` and multiplying ciphertexts decrypts to **`g ^ (v1 + v2)`**! -/
theorem elgamal_homomorphic_exact {G : Type*} [CommGroup G]
    (g m1 m2 : G) (x r1 r2 v1 v2 : ℕ) :
    let h := g ^ x
    let dec := fun ct : G × G => ct.2 * (ct.1 ^ x)⁻¹
    dec ((g ^ r1) * (g ^ r2), (m1 * h ^ r1) * (m2 * h ^ r2)) = m1 * m2 ∧
    dec ((g ^ r1) * (g ^ r2), ((g ^ v1) * h ^ r1) * ((g ^ v2) * h ^ r2)) = g ^ (v1 + v2) := by
  intro h dec
  have hmul : ∀ a b : G, dec ((g ^ r1) * (g ^ r2), (a * h ^ r1) * (b * h ^ r2)) = a * b := by
    intro a b
    dsimp only [dec, h]
    rw [← pow_add g r1 r2, ← pow_mul g x r1, ← pow_mul g x r2]
    have hre : a * g ^ (x * r1) * (b * g ^ (x * r2)) = (a * b) * g ^ ((r1 + r2) * x) := by
      rw [mul_mul_mul_comm, ← pow_add, show x * r1 + x * r2 = (r1 + r2) * x by ring]
    rw [hre, ← pow_mul, mul_assoc, mul_inv_cancel, mul_one]
  exact ⟨hmul m1 m2, by rw [hmul (g ^ v1) (g ^ v2), pow_add]⟩

/-- **Blind ElGamal Decryption Protocol Exactness**:
    in ANY `[CommGroup G]` with `h = g ^ x`, blinding ciphertext `(c1, c2) = (g ^ r, m * h ^ r)`
    with randomness `(u, t)` to `(c1 * g ^ u, c2 * h ^ u * t)` and querying a decryption oracle
    `dec (c1', c2') = c2' * (c1' ^ x)⁻¹` yields `m * t`, so unblinding by `* t⁻¹` recovers `m`! -/
theorem elgamal_blind_decryption_exact {G : Type*} [CommGroup G]
    (g m t : G) (x r u : ℕ) :
    let h := g ^ x
    let c1 := g ^ r
    let c2 := m * h ^ r
    let c1' := c1 * g ^ u
    let c2' := c2 * h ^ u * t
    (c2' * (c1' ^ x)⁻¹) * t⁻¹ = m := by
  intro h c1 c2 c1' c2'
  dsimp only [c1', c2', c1, c2, h]
  rw [← pow_add g r u, ← pow_mul g (r + u) x, mul_assoc m ((g ^ x) ^ r), ← pow_add (g ^ x) r u,
      ← pow_mul g x (r + u), mul_comm x (r + u)]
  rw [mul_right_comm (m * g ^ ((r + u) * x)) t (g ^ ((r + u) * x))⁻¹,
      mul_inv_cancel_right, mul_inv_cancel_right]

end KASUMIFEALElGamal
