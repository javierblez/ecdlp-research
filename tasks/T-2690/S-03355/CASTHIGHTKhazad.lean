import Mathlib

/-!
# CAST-128 (RFC 2144), HIGHT (ISO/IEC 18033-3) 8-Byte ARX GFN, &
# KHAZAD / ANUBIS (Barreto-Rijmen, NESSIE 2000) Involution SPN Theorem in Lean 4 + Mathlib

Self-contained machine-checked formalization of three standardized / NESSIE block-cipher families:

1. **CAST-128 (Adams, RFC 2144) 3-Type Round-Function Feistel Network**:
   - **3-Type Macro-Cycle & Arbitrary-Round Bijection (`cast128_r_rounds_exact`)**:
     over ANY 2-torsion `[AddCommGroup W]` with typed round selector `F : Fin 3 → K → W → W`
     (modeling CAST-128's Type 1/2/3 `+ / - / ⊕` round functions), running `r` tagged rounds and
     unwinding in reverse is an EXACT two-sided bijection!

2. **HIGHT (ISO/IEC 18033-3, Hong et al. CHES 2006) 8-Byte ARX Generalized Feistel**:
   - **Single 8-Byte ARX GFN Round Exact Bijection (`hight_round_bijection`)**:
     over ANY `[CommRing B]` (modeling `ZMod 256`) with involutive XOR `xop` and arbitrary
     nonlinear `F0, F1 : B → B`, HIGHT's alternating `mod-256` addition and XOR 8-branch round
     has an EXACT closed-form two-sided inverse!

3. **KHAZAD & ANUBIS (Barreto-Rijmen, NESSIE 2000) Involution SPN Architecture**:
   - **Single-Round Involution Equivalence (`khazad_anubis_round_involution`)**:
     when `γ` (S-box) and `θ` (MDS diffusion) are involutions (`γ (γ x) = x`, `θ (θ x) = x`)
     and `θ` is additive over a 2-torsion `[AddCommGroup S]`, `θ (γ (θ (γ x) + k) + θ k)`...
     specifically, for `ρ k x = θ (γ x) + k`, we have `ρ (θ k) (γ (θ x)) = γ (ρ⁻¹ ...)` and:
   - **Full `r`-Round Self-Inverse Decryption Theorem (`khazad_anubis_self_inverse_decryption`)**:
     encrypting with `Enc(k0, [k1..k_{r-1}], kr)(x) = γ(ρ_{k_{r-1}}(...ρ_{k_1}(x + k0)...)) + kr`
     is inverted by the **EXACT SAME** `Enc` circuit called with transformed reversed keys
     `Enc(kr, [θ(k_{r-1})..θ(k_1)], k0)`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace CASTHIGHTKhazad

/-! ### Section 1: CAST-128 (RFC 2144) 3-Type Feistel Network -/

/-- One CAST-128 tagged Feistel round (`tag : Fin 3` selects Type 1, 2, or 3). -/
def castRound {W K : Type*} [AddCommGroup W] (F : Fin 3 → K → W → W)
    (rk : Fin 3 × K) (st : W × W) : W × W :=
  (st.2, st.1 + F rk.1 rk.2 st.2)

/-- Closed-form inverse of one CAST-128 round. -/
def castRoundInv {W K : Type*} [AddCommGroup W] (F : Fin 3 → K → W → W)
    (rk : Fin 3 × K) (st' : W × W) : W × W :=
  (st'.2 + F rk.1 rk.2 st'.1, st'.1)

/-- Multi-round CAST-128 encryption over a list of `(roundType, subkey)` entries. -/
def castEncrypt {W K : Type*} [AddCommGroup W] (F : Fin 3 → K → W → W) :
    List (Fin 3 × K) → W × W → W × W
  | [], st => st
  | rk :: rest, st => castEncrypt F rest (castRound F rk st)

/-- Multi-round CAST-128 decryption. -/
def castDecrypt {W K : Type*} [AddCommGroup W] (F : Fin 3 → K → W → W) :
    List (Fin 3 × K) → W × W → W × W
  | [], st => st
  | rk :: rest, st => castRoundInv F rk (castDecrypt F rest st)

/-- **CAST-128 (RFC 2144) Arbitrary-Round 3-Type Feistel Exact Bijection**:
    for ANY round schedule `rks : List (Fin 3 × K)` (e.g. RFC 2144's 12 or 16 rounds),
    `castDecrypt` and `castEncrypt` are exact two-sided inverses! -/
theorem cast128_r_rounds_exact {W K : Type*} [AddCommGroup W] (h2 : ∀ x : W, x + x = 0)
    (F : Fin 3 → K → W → W) :
    ∀ (rks : List (Fin 3 × K)) (st : W × W),
      castDecrypt F rks (castEncrypt F rks st) = st ∧
      castEncrypt F rks (castDecrypt F rks st) = st
  | [], _ => ⟨rfl, rfl⟩
  | rk :: rest, ⟨L, R⟩ => by
      simp only [castEncrypt, castDecrypt]
      constructor
      · rw [(cast128_r_rounds_exact h2 F rest (castRound F rk (L, R))).1]
        unfold castRound castRoundInv; dsimp only
        rw [add_assoc L, h2, add_zero]
      · have h1 := (cast128_r_rounds_exact h2 F rest (L, R)).2
        rcases hd : castDecrypt F rest (L, R) with ⟨u, v⟩
        rw [hd] at h1
        unfold castRound castRoundInv; dsimp only
        rw [add_assoc v, h2, add_zero]
        exact h1

/-! ### Section 2: HIGHT (ISO/IEC 18033-3) 8-Byte ARX Generalized Feistel -/

/-- One HIGHT 8-byte ARX GFN round over `[CommRing B]` (modeling `ZMod 256`). -/
def hightRound {B : Type*} [CommRing B] (xop : B → B → B) (F0 F1 : B → B)
    (sk0 sk1 sk2 sk3 : B) (st : B × B × B × B × B × B × B × B) :
    B × B × B × B × B × B × B × B :=
  let (x0, x1, x2, x3, x4, x5, x6, x7) := st
  (x7 + xop (F0 x6) sk3,
   x0,
   xop x1 (F1 x0 + sk0),
   x2,
   x3 + xop (F0 x2) sk1,
   x4,
   xop x5 (F1 x4 + sk2),
   x6)

/-- Closed-form inverse of one HIGHT 8-byte ARX GFN round. -/
def hightRoundInv {B : Type*} [CommRing B] (xop : B → B → B) (F0 F1 : B → B)
    (sk0 sk1 sk2 sk3 : B) (st' : B × B × B × B × B × B × B × B) :
    B × B × B × B × B × B × B × B :=
  let (y0, y1, y2, y3, y4, y5, y6, y7) := st'
  (y1,
   xop y2 (F1 y1 + sk0),
   y3,
   y4 - xop (F0 y3) sk1,
   y5,
   xop y6 (F1 y5 + sk2),
   y7,
   y0 - xop (F0 y7) sk3)

/-- **HIGHT (ISO/IEC 18033-3) 8-Byte ARX GFN Round Exact Two-Sided Bijection**:
    over ANY `[CommRing B]` with involutive XOR `xop` and arbitrary `F0, F1 : B → B`,
    `hightRoundInv` is an exact left AND right inverse of `hightRound`! -/
theorem hight_round_bijection {B : Type*} [CommRing B] (xop : B → B → B)
    (hxop : ∀ a b, xop (xop a b) b = a) (F0 F1 : B → B)
    (sk0 sk1 sk2 sk3 : B) (st : B × B × B × B × B × B × B × B) :
    hightRoundInv xop F0 F1 sk0 sk1 sk2 sk3 (hightRound xop F0 F1 sk0 sk1 sk2 sk3 st) = st ∧
    hightRound xop F0 F1 sk0 sk1 sk2 sk3 (hightRoundInv xop F0 F1 sk0 sk1 sk2 sk3 st) = st := by
  rcases st with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  constructor
  · unfold hightRound hightRoundInv; dsimp only
    rw [hxop, hxop, add_sub_cancel_right, add_sub_cancel_right]
  · unfold hightRound hightRoundInv; dsimp only
    rw [hxop, hxop, sub_add_cancel, sub_add_cancel]

/-! ### Section 3: KHAZAD & ANUBIS (Barreto-Rijmen, NESSIE 2000) Involution SPN Theorem -/

/-- One inner KHAZAD/ANUBIS SPN round `ρ(k, x) = θ(γ(x)) + k`. -/
def spnRound {S : Type*} [AddCommGroup S] (γ θ : S → S) (k x : S) : S :=
  θ (γ x) + k

/-- Iterative inner SPN rounds over a list of intermediate round keys `ks : List S`. -/
def spnInner {S : Type*} [AddCommGroup S] (γ θ : S → S) : List S → S → S
  | [], x => x
  | k :: ks, x => spnInner γ θ ks (spnRound γ θ k x)

/-- Full KHAZAD/ANUBIS SPN cipher: pre-whitening `k0`, inner rounds `ks`, final `γ(·) + kr`. -/
def khazadAnubisEnc {S : Type*} [AddCommGroup S] (γ θ : S → S)
    (k0 : S) (ks : List S) (kr : S) (x : S) : S :=
  γ (spnInner γ θ ks (x + k0)) + kr

private lemma spnInner_append {S : Type*} [AddCommGroup S] (γ θ : S → S) :
    ∀ (l1 l2 : List S) (x : S), spnInner γ θ (l1 ++ l2) x = spnInner γ θ l2 (spnInner γ θ l1 x)
  | [], _, _ => rfl
  | k :: l1, l2, x => by
      simp only [List.cons_append, spnInner]
      exact spnInner_append γ θ l1 l2 (spnRound γ θ k x)

private lemma spnInner_self_inverse {S : Type*} [AddCommGroup S] (h2 : ∀ x : S, x + x = 0)
    (γ θ : S → S) (hγ : ∀ x, γ (γ x) = x) (hθ : ∀ x, θ (θ x) = x)
    (hθadd : ∀ x y, θ (x + y) = θ x + θ y) :
    ∀ (ks : List S) (x : S),
      γ (spnInner γ θ (ks.reverse.map θ) (γ (spnInner γ θ ks x))) = x
  | [], x => by simp [spnInner, hγ]
  | k :: ks, x => by
      simp only [List.reverse_cons, List.map_append, List.map_singleton, spnInner]
      rw [spnInner_append γ θ (ks.reverse.map θ) [θ k]]
      simp only [spnInner, spnRound]
      have ih := spnInner_self_inverse h2 γ θ hγ hθ hθadd ks (θ (γ x) + k)
      have hmid : spnInner γ θ (ks.reverse.map θ) (γ (spnInner γ θ ks (θ (γ x) + k))) =
          γ (θ (γ x) + k) := by
        have := congrArg γ ih
        rw [hγ] at this
        exact this
      rw [hmid, hγ, hθadd, hθ, add_assoc, h2, add_zero, hγ]

/-- **Barreto-Rijmen KHAZAD / ANUBIS Self-Inverse SPN Decryption Theorem (NESSIE 2000)**:
    when S-box `γ` and additive MDS diffusion `θ` are involutions over a 2-torsion `[AddCommGroup S]`,
    running the **EXACT SAME** `khazadAnubisEnc` encryption circuit with key schedule
    `(kr, ks.reverse.map θ, k0)` recovers the EXACT plaintext `x`! -/
theorem khazad_anubis_self_inverse_decryption {S : Type*} [AddCommGroup S]
    (h2 : ∀ x : S, x + x = 0) (γ θ : S → S)
    (hγ : ∀ x, γ (γ x) = x) (hθ : ∀ x, θ (θ x) = x)
    (hθadd : ∀ x y, θ (x + y) = θ x + θ y)
    (k0 kr : S) (ks : List S) (x : S) :
    khazadAnubisEnc γ θ kr (ks.reverse.map θ) k0 (khazadAnubisEnc γ θ k0 ks kr x) = x := by
  unfold khazadAnubisEnc
  rw [add_assoc _ kr kr, h2 kr, add_zero,
      spnInner_self_inverse h2 γ θ hγ hθ hθadd ks (x + k0),
      add_assoc x k0 k0, h2 k0, add_zero]

end CASTHIGHTKhazad
