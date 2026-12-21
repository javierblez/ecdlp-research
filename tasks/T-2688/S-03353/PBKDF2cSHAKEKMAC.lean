import Mathlib

/-!
# PBKDF2 (RFC 8018), NIST SP 800-185 `cSHAKE`/`KMAC` Prefix-Free Domain Separation,
# & SHA-512 (FIPS 180-4) Message-Schedule Bijection in Lean 4 + Mathlib

Self-contained machine-checked formalization of three NIST/IETF key-derivation & hash standards:

1. **PBKDF2 (RFC 8018 / PKCS #5 v2.1) Iterative PRF XOR-Chain**:
   - **Iterative Step Decomposition (`pbkdf2_chain_succ`)**:
     over any 2-torsion `[AddCommGroup B]` (`∀ x, x + x = 0`), defining `pbkdf2Chain f u c`
     as `U_1 ⊕ U_2 ⊕ ... ⊕ U_c` (`U_1 = u`, `U_{k+1} = f U_k`), `pbkdf2Chain f u (c + 1) =
     pbkdf2Chain f u c + f^[c] u`!
   - **Fixed-Point Parity Cancellation (`pbkdf2_fixed_point_parity`)**:
     if `f u = u`, then `pbkdf2Chain f u (2 * k) = 0` and `pbkdf2Chain f u (2 * k + 1) = u`!

2. **NIST SP 800-185 (`cSHAKE` & `KMAC`) Prefix-Free `encode_string` Domain Separation**:
   - **Length-Prefixed Encoding Injectivity (`sp800_185_encode_injective`)**:
     defining `encStr (s : List ℕ) : List ℕ := s.length :: s`, if `encStr a1 ++ b1 = encStr a2 ++ b2`,
     then **`a1 = a2 ∧ b1 = b2`**!
   - **Full `KMAC`/`cSHAKE` Tuple Domain-Separation Injectivity (`kmac_domain_separation_injective`)**:
     concatenating `encStr N ++ encStr S ++ encStr K ++ X` uniquely determines all four fields
     `(N, S, K, X)` — proving NO customization string `S` or key `K` can cause cross-domain
     transcript collisions!

3. **SHA-512 (FIPS 180-4) 16-Word Message-Schedule Shift-Register Bijection**:
   - **Message-Schedule Step Exact Bijection (`sha512_schedule_step_bijection`)**:
     over ANY `[CommRing R]` (modeling `ZMod (2^64)`), the 16-word sliding schedule step
     `w_new = σ1 w14 + w9 + σ0 w1 + w0` shifting `(w0, w1, ..., w15) ↦ (w1, ..., w15, w_new)`
     is an EXACT two-sided bijection recovering `w0 = w_new - σ1 w14 - w9 - σ0 w1`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace PBKDF2cSHAKEKMAC

/-! ### Section 1: PBKDF2 (RFC 8018) Iterative PRF XOR-Chain -/

/-- PBKDF2 `c`-iteration XOR sum `U_1 ⊕ U_2 ⊕ ... ⊕ U_c` where `U_{k+1} = f U_k` (`c = 0` gives `0`). -/
def pbkdf2Chain {B : Type*} [AddCommGroup B] (f : B → B) (u : B) : ℕ → B
  | 0 => 0
  | c + 1 => pbkdf2Chain f u c + (f^[c] u)

/-- **PBKDF2 Single-Iteration & Step-Unfolding Law**:
    `pbkdf2Chain f u 1 = u` and `pbkdf2Chain f u (c + 1) = pbkdf2Chain f u c + f^[c] u`. -/
theorem pbkdf2_chain_succ {B : Type*} [AddCommGroup B] (f : B → B) (u : B) (c : ℕ) :
    pbkdf2Chain f u 1 = u ∧
    pbkdf2Chain f u (c + 1) = pbkdf2Chain f u c + (f^[c] u) :=
  ⟨by simp [pbkdf2Chain], rfl⟩

/-- **PBKDF2 Fixed-Point Parity Law**:
    in any 2-torsion `[AddCommGroup B]` (`∀ x, x + x = 0`), if `f u = u`, then
    even iteration counts cancel to `0` (`pbkdf2Chain f u (2 * k) = 0`) and odd iteration counts
    equal `u` (`pbkdf2Chain f u (2 * k + 1) = u`)! -/
theorem pbkdf2_fixed_point_parity {B : Type*} [AddCommGroup B] (h2 : ∀ x : B, x + x = 0)
    (f : B → B) (u : B) (hfix : f u = u) :
    ∀ k : ℕ, pbkdf2Chain f u (2 * k) = 0 ∧ pbkdf2Chain f u (2 * k + 1) = u := by
  have hiter : ∀ n : ℕ, f^[n] u = u := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
  intro k
  induction k with
  | zero =>
      simp [pbkdf2Chain]
  | succ k ih =>
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have h2k1 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := rfl
      have heven : pbkdf2Chain f u (2 * (k + 1)) = 0 := by
        rw [h2k, pbkdf2Chain, ih.2, hiter, h2]
      refine ⟨heven, ?_⟩
      rw [h2k1, pbkdf2Chain, heven, hiter, zero_add]

/-! ### Section 2: NIST SP 800-185 (`cSHAKE` / `KMAC`) Prefix-Free Domain Separation -/

/-- NIST SP 800-185 length-prefixed `encode_string(s) = left_encode(|s|) || s` modeled on `List ℕ`. -/
def encStr (s : List ℕ) : List ℕ :=
  s.length :: s

/-- **NIST SP 800-185 Prefix-Free `encode_string` Injectivity**:
    if `encStr a1 ++ b1 = encStr a2 ++ b2`, then **`a1 = a2 ∧ b1 = b2`**! -/
theorem sp800_185_encode_injective (a1 a2 b1 b2 : List ℕ)
    (h : encStr a1 ++ b1 = encStr a2 ++ b2) :
    a1 = a2 ∧ b1 = b2 := by
  unfold encStr at h
  simp only [List.cons_append] at h
  injection h with hlen htail
  exact List.append_inj htail hlen

/-- **NIST SP 800-185 `cSHAKE` / `KMAC` Full Domain-Separation Injectivity**:
    encoding function name `N`, customization string `S`, key `K`, and message `X` as
    `encStr N ++ encStr S ++ encStr K ++ X` is strictly injective on `(N, S, K, X)`! -/
theorem kmac_domain_separation_injective
    (N1 N2 S1 S2 K1 K2 X1 X2 : List ℕ)
    (h : encStr N1 ++ encStr S1 ++ encStr K1 ++ X1 = encStr N2 ++ encStr S2 ++ encStr K2 ++ X2) :
    N1 = N2 ∧ S1 = S2 ∧ K1 = K2 ∧ X1 = X2 := by
  simp only [List.append_assoc] at h
  rcases sp800_185_encode_injective N1 N2 _ _ h with ⟨hN, hrest1⟩
  rcases sp800_185_encode_injective S1 S2 _ _ hrest1 with ⟨hS, hrest2⟩
  rcases sp800_185_encode_injective K1 K2 _ _ hrest2 with ⟨hK, hX⟩
  exact ⟨hN, hS, hK, hX⟩

/-! ### Section 3: SHA-512 (FIPS 180-4) 16-Word Message-Schedule Shift-Register Bijection -/

/-- One step of the FIPS 180-4 SHA-512 16-word message-schedule register `Fin 16 → R`. -/
def sha512SchedStep {R : Type*} [CommRing R] (σ0 σ1 : R → R) (W : Fin 16 → R) : Fin 16 → R :=
  fun i =>
    if h : i.val < 15 then
      W ⟨i.val + 1, by omega⟩
    else
      σ1 (W 14) + W 9 + σ0 (W 1) + W 0

/-- Exact closed-form inverse of one SHA-512 message-schedule step recovering `W 0`. -/
def sha512SchedStepInv {R : Type*} [CommRing R] (σ0 σ1 : R → R) (W' : Fin 16 → R) : Fin 16 → R :=
  fun i =>
    if h : i.val = 0 then
      W' 15 - σ1 (W' 13) - W' 8 - σ0 (W' 0)
    else
      W' ⟨i.val - 1, by omega⟩

/-- **SHA-512 (FIPS 180-4) 16-Word Message-Schedule Exact Two-Sided Bijection**:
    over ANY `[CommRing R]` (modeling `ZMod (2^64)`) and ANY `σ0, σ1 : R → R`,
    `sha512SchedStepInv` is an exact left AND right inverse of `sha512SchedStep`! -/
theorem sha512_schedule_step_bijection {R : Type*} [CommRing R] (σ0 σ1 : R → R)
    (W : Fin 16 → R) :
    sha512SchedStepInv σ0 σ1 (sha512SchedStep σ0 σ1 W) = W ∧
    sha512SchedStep σ0 σ1 (sha512SchedStepInv σ0 σ1 W) = W := by
  constructor
  · funext i
    fin_cases i <;> simp [sha512SchedStepInv, sha512SchedStep] <;> ring
  · funext i
    fin_cases i <;> simp [sha512SchedStepInv, sha512SchedStep] <;> ring

end PBKDF2cSHAKEKMAC
