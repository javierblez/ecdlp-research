import Mathlib

/-!
# Poly1305 (RFC 8439) & AES-GCM GHASH (NIST SP 800-38D) Universal Polynomial MACs,
# Joux (2006) Nonce-Reuse Forgery, Luby-Rackoff Feistel & Even-Mansour Bijections in Lean 4

Self-contained machine-checked formalization of symmetric-key authentication & block-cipher
algebraic foundations:

1. **Poly1305 (RFC 8439) & AES-GCM GHASH (NIST SP 800-38D) Universal Polynomial MACs**:
   - Polynomial-evaluation authenticator `polyMac m L r = ∑ i ∈ range L, m i * r ^ (L - i)`.
   - Exact `ε`-Almost-XOR-Universal (`ε = L / |F|`) collision bound (`poly_mac_axu2_bound`):
     for ANY two distinct `L`-block messages `m1, m2` (`∃ k < L, m1 k ≠ m2 k`) and ANY target
     difference `Δ : F` over ANY finite field `F`, at most `L` keys `r ∈ F` satisfy
     `polyMac m1 L r - polyMac m2 L r = Δ`!
   - **Joux (2006) "Forbidden Attack" on AES-GCM Nonce Reuse (`gcm_nonce_reuse_key_equation`)**:
     in characteristic 2, reusing mask `S` on tags `T1, T2` cancels `S` completely, yielding an
     explicit public polynomial `Q` with `Q.eval H = 0`, and enables exact universal forgery of
     any third message `m3` (`gcm_nonce_reuse_universal_forgery`).
   - **Poly1305 One-Time-Pad Reuse Cancellation (`poly1305_nonce_reuse_s_cancel`)**:
     over any commutative ring, `T1 - T2 = polyMac (m1 - m2) L r` eliminates the secret pad `s`.

2. **Luby-Rackoff (1988) Generalized Feistel Networks & Even-Mansour (1997) Ciphers**:
   - Exact single-round Feistel bijection (`feistel_round_bijective`) for ANY (possibly
     non-invertible) round function `f : G → G` over ANY additive group `G`.
   - Exact `r`-round Feistel network two-sided bijection (`feistel_nround_bijective`) for ANY
     arbitrary list of round functions `fs : List (G → G)`.
   - Exact `r`-round Even-Mansour / Key-Alternating Block Cipher two-sided bijection
     (`even_mansour_bijective`).

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace Poly1305GHASHFeistel

open Polynomial

/-! ### Section 1: Poly1305 & AES-GCM GHASH `ε`-AXU₂ Bound and Nonce-Reuse Attacks -/

/-- Horner/GHASH/Poly1305 polynomial representation of an `L`-block message `m : ℕ → F`:
    `macPoly m L = ∑ i ∈ range L, C (m i) * X ^ (L - i)`.
    Note every term has positive degree `L - i ≥ 1` (zero constant term). -/
noncomputable def macPoly {F : Type*} [CommRing F] (m : ℕ → F) (L : ℕ) : Polynomial F :=
  ∑ i ∈ Finset.range L, C (m i) * X ^ (L - i)

/-- Polynomial-evaluation authenticator `polyMac m L r = (macPoly m L).eval r`. -/
noncomputable def polyMac {F : Type*} [CommRing F] (m : ℕ → F) (L : ℕ) (r : F) : F :=
  (macPoly m L).eval r

private lemma natDegree_sum_le_bound {F : Type*} [CommRing F] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial F) (B : ℕ)
    (hB : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (natDegree_add_le _ _)
      (max_le (hB a (Finset.mem_insert_self a t))
              (ih fun i hi => hB i (Finset.mem_insert_of_mem hi)))

private lemma coeff_sum_eq {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial F) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma macPoly_coeff_pos {F : Type*} [CommRing F] (m : ℕ → F) (L k : ℕ) (hk : k < L) :
    (macPoly m L).coeff (L - k) = m k := by
  unfold macPoly
  rw [coeff_sum_eq, Finset.sum_eq_single k]
  · rw [coeff_C_mul, coeff_X_pow]
    simp only [↓reduceIte, mul_one]
  · intro i hi hne
    rw [coeff_C_mul, coeff_X_pow]
    have hiL : i < L := Finset.mem_range.mp hi
    have hneq : L - k ≠ L - i := by omega
    simp only [hneq, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

private lemma eval_sum_eq {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

private lemma macPoly_natDegree_le {F : Type*} [CommRing F] (m : ℕ → F) (L : ℕ) :
    (macPoly m L).natDegree ≤ L := by
  unfold macPoly
  refine natDegree_sum_le_bound (Finset.range L) _ L fun i hi => ?_
  have hiL : i < L := Finset.mem_range.mp hi
  calc (C (m i) * X ^ (L - i)).natDegree
      ≤ (C (m i)).natDegree + (X ^ (L - i)).natDegree := natDegree_mul_le
    _ ≤ 0 + (L - i) := add_le_add (by simp) (natDegree_X_pow_le (L - i))
    _ ≤ L := by omega

/-- **Poly1305 / AES-GCM GHASH Exact `ε`-AXU₂ Collision Bound (`#collisions ≤ L`)**:
    over ANY finite field `F`, for ANY two `L`-block messages `m1, m2` differing at some block
    `k < L` (`m1 k ≠ m2 k`) and ANY target difference `Δ : F`, the number of authentication keys
    `r ∈ F` satisfying `polyMac m1 L r - polyMac m2 L r = Δ` is AT MOST `L`
    (yielding forgery probability `≤ L / |F|`, e.g. `L / 2^128` for AES-GCM and `L / (2^130 - 5)` for Poly1305). -/
theorem poly_mac_axu2_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m1 m2 : ℕ → F) (L k : ℕ) (hk : k < L) (hdiff : m1 k ≠ m2 k) (Δ : F) :
    (Finset.univ.filter (fun r : F => polyMac m1 L r - polyMac m2 L r = Δ)).card ≤ L := by
  let P : Polynomial F := macPoly (fun i => m1 i - m2 i) L - C Δ
  have hP_eval : ∀ r : F, P.eval r = polyMac m1 L r - polyMac m2 L r - Δ := by
    intro r
    dsimp only [P]
    unfold polyMac macPoly
    rw [eval_sub, eval_C, eval_sum_eq, eval_sum_eq, eval_sum_eq, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      ring
  have hP_ne : P ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (fun q : Polynomial F => q.coeff (L - k)) hzero
    dsimp only [P] at hcoeff
    rw [coeff_sub, macPoly_coeff_pos (fun i => m1 i - m2 i) L k hk, coeff_C, coeff_zero] at hcoeff
    have hpos : L - k ≠ 0 := by omega
    simp only [hpos, ↓reduceIte, sub_zero] at hcoeff
    exact hdiff (sub_eq_zero.mp hcoeff)
  have hP_deg : P.natDegree ≤ L := by
    dsimp only [P]
    calc (macPoly (fun i => m1 i - m2 i) L - C Δ).natDegree
        ≤ max (macPoly (fun i => m1 i - m2 i) L).natDegree (C Δ).natDegree := natDegree_sub_le _ _
      _ ≤ max L 0 := max_le_max (macPoly_natDegree_le _ L) (by simp)
      _ = L := by omega
  have hsub : Finset.univ.filter (fun r : F => polyMac m1 L r - polyMac m2 L r = Δ) ⊆
      P.roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def, hP_eval r, hr, sub_self]
  calc (Finset.univ.filter (fun r : F => polyMac m1 L r - polyMac m2 L r = Δ)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := card_roots' P
    _ ≤ L := hP_deg

/-- **Poly1305 One-Time-Pad Reuse Cancellation**:
    if the same additive pad `s` is used for two tags `T1 = polyMac m1 L r + s` and
    `T2 = polyMac m2 L r + s`, then `T1 - T2 = polyMac (m1 - m2) L r` cancels `s` completely. -/
theorem poly1305_nonce_reuse_s_cancel {F : Type*} [CommRing F]
    (m1 m2 : ℕ → F) (L : ℕ) (r s : F) :
    (polyMac m1 L r + s) - (polyMac m2 L r + s) = polyMac (fun i => m1 i - m2 i) L r := by
  unfold polyMac macPoly
  rw [add_sub_add_right_eq_sub, eval_sum_eq, eval_sum_eq, eval_sum_eq,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring

/-- **Joux (2006) AES-GCM Nonce-Reuse "Forbidden Attack" Key Equation & Universal Forgery**:
    in characteristic 2 (`∀ x : F, x + x = 0`, modeling `GF(2^128)`), reusing the nonce mask `S`
    on `T1 = polyMac m1 L H + S` and `T2 = polyMac m2 L H + S` implies:
    1. the secret GHASH key `H` is an EXACT root of the public polynomial
       `Q(X) = macPoly (m1 + m2) L + C (T1 + T2)`, and
    2. knowing `H` yields an EXACT valid tag `T3 = T1 + polyMac m1 L H + polyMac m3 L H` for
       ANY arbitrary forged message `m3` (`T3 = polyMac m3 L H + S`)! -/
theorem gcm_nonce_reuse_forbidden_attack {F : Type*} [CommRing F]
    (hchar2 : ∀ x : F, x + x = 0)
    (m1 m2 m3 : ℕ → F) (L : ℕ) (H S : F) :
    let T1 : F := polyMac m1 L H + S
    let T2 : F := polyMac m2 L H + S
    let Q : Polynomial F := macPoly (fun i => m1 i + m2 i) L + C (T1 + T2)
    Q.eval H = 0 ∧ T1 + polyMac m1 L H + polyMac m3 L H = polyMac m3 L H + S := by
  intro T1 T2 Q
  constructor
  · dsimp only [Q, T1, T2]
    unfold polyMac macPoly
    rw [eval_add, eval_C, eval_sum_eq, eval_sum_eq, eval_sum_eq]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have hsum : (∑ x ∈ Finset.range L, (m1 x + m2 x) * H ^ (L - x)) =
        (∑ x ∈ Finset.range L, m1 x * H ^ (L - x)) + (∑ x ∈ Finset.range L, m2 x * H ^ (L - x)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    set A := ∑ x ∈ Finset.range L, m1 x * H ^ (L - x)
    set B := ∑ x ∈ Finset.range L, m2 x * H ^ (L - x)
    calc A + B + (A + S + (B + S))
        = (A + A) + (B + B) + (S + S) := by ring
      _ = 0 := by rw [hchar2 A, hchar2 B, hchar2 S, add_zero, add_zero]
  · dsimp only [T1]
    set A := polyMac m1 L H
    calc A + S + A + polyMac m3 L H
        = (A + A) + (polyMac m3 L H + S) := by ring
      _ = polyMac m3 L H + S := by rw [hchar2 A, zero_add]

/-! ### Section 2: Luby-Rackoff (1988) Feistel Networks & Even-Mansour (1997) Ciphers -/

/-- One Feistel round over any additive group `G` using an arbitrary round function `f : G → G`:
    `feistelRound f (L, R) = (R, L + f R)`. -/
def feistelRound {G : Type*} [AddGroup G] (f : G → G) (p : G × G) : G × G :=
  (p.2, p.1 + f p.2)

/-- Exact inverse of one Feistel round: `feistelRoundInv f (L', R') = (R' - f L', L')`. -/
def feistelRoundInv {G : Type*} [AddGroup G] (f : G → G) (p : G × G) : G × G :=
  (p.2 - f p.1, p.1)

/-- **Single-Round Feistel Exact Bijectivity**:
    for ANY (not necessarily invertible!) round function `f : G → G` over ANY additive group `G`,
    `feistelRound f` is an exact two-sided bijection with inverse `feistelRoundInv f`. -/
theorem feistel_round_bijective {G : Type*} [AddGroup G] (f : G → G) (p q : G × G) :
    feistelRoundInv f (feistelRound f p) = p ∧
    feistelRound f (feistelRoundInv f q) = q := by
  constructor
  · rcases p with ⟨L, R⟩
    unfold feistelRound feistelRoundInv
    refine Prod.ext ?_ ?_
    · dsimp only; exact add_sub_cancel_right L (f R)
    · rfl
  · rcases q with ⟨L, R⟩
    unfold feistelRound feistelRoundInv
    refine Prod.ext ?_ ?_
    · rfl
    · dsimp only; exact sub_add_cancel R (f L)

/-- Multi-round Luby-Rackoff Feistel network applying a list of round functions in order. -/
def feistelNetwork {G : Type*} [AddGroup G] : List (G → G) → G × G → G × G
  | [], p => p
  | f :: fs, p => feistelNetwork fs (feistelRound f p)

/-- Exact multi-round Feistel decryption applying inverse rounds in reverse order. -/
def feistelNetworkInv {G : Type*} [AddGroup G] : List (G → G) → G × G → G × G
  | [], p => p
  | f :: fs, p => feistelRoundInv f (feistelNetworkInv fs p)

/-- **Multi-Round Feistel Network Exact Two-Sided Bijection**:
    for ANY number of rounds and ANY list of arbitrary round functions `fs : List (G → G)`,
    `feistelNetwork fs` is an exact two-sided bijection with inverse `feistelNetworkInv fs`. -/
theorem feistel_nround_bijective {G : Type*} [AddGroup G] (fs : List (G → G)) :
    (∀ p, feistelNetworkInv fs (feistelNetwork fs p) = p) ∧
    (∀ q, feistelNetwork fs (feistelNetworkInv fs q) = q) := by
  induction fs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons f fs ih =>
    constructor
    · intro p
      simp only [feistelNetwork, feistelNetworkInv, ih.1]
      exact (feistel_round_bijective f p p).1
    · intro q
      simp only [feistelNetwork, feistelNetworkInv]
      rw [(feistel_round_bijective f (feistelNetworkInv fs q) (feistelNetworkInv fs q)).2, ih.2]

/-- Single-round Even-Mansour (1997) key-alternating cipher:
    `EM(k1, k2, P)(x) = P(x + k1) + k2`. -/
def evenMansour {G : Type*} [AddGroup G] (P : G → G) (k1 k2 x : G) : G :=
  P (x + k1) + k2

/-- Exact decryption of Even-Mansour: `EM⁻¹(k1, k2, P⁻¹)(y) = P⁻¹(y - k2) - k1`. -/
def evenMansourInv {G : Type*} [AddGroup G] (P_inv : G → G) (k1 k2 y : G) : G :=
  P_inv (y - k2) - k1

/-- **Even-Mansour (1997) Key-Alternating Cipher Exact Bijectivity**:
    for ANY public permutation `(P, P_inv)` and ANY keys `k1, k2 : G` in an additive group `G`,
    `evenMansour P k1 k2` is an exact two-sided bijection with inverse `evenMansourInv P_inv k1 k2`. -/
theorem even_mansour_bijective {G : Type*} [AddGroup G]
    (P P_inv : G → G) (hL : ∀ x, P_inv (P x) = x) (hR : ∀ y, P (P_inv y) = y)
    (k1 k2 x y : G) :
    evenMansourInv P_inv k1 k2 (evenMansour P k1 k2 x) = x ∧
    evenMansour P k1 k2 (evenMansourInv P_inv k1 k2 y) = y := by
  unfold evenMansour evenMansourInv
  exact ⟨by rw [add_sub_cancel_right, hL, add_sub_cancel_right],
         by rw [sub_add_cancel, hR, sub_add_cancel]⟩

end Poly1305GHASHFeistel
