import Mathlib

/-!
# T-2477: BIP-32 Hierarchical Deterministic Key Derivation in Lean 4
# Non-Hardened Parent/Sibling Recovery, Key-Chain Completeness, & Hardened-Derivation Immunity

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` satisfying `r • P = 0` and `P ≠ 0` (prime `r`):

1. **Prime-Order Group Core**: `ZMod r` scalar multiplication `ecMul`, algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), and injectivity (`ecMul_injective`).
2. **BIP-32 Non-Hardened Key Derivation & Multi-Level Key-Chain Completeness**:
   - Extended private/public keys `(k, c)` and `(K, c)` with `xpubOf P (k, c) = ([k]P, c)`,
   - Single-step non-hardened derivation `ckdPrivNonHardened` / `ckdPubNonHardened`,
   - Public derivation completeness `K_i = K_par + [IL]P` (`bip32_nonhardened_pub_commutes`),
   - Arbitrary-depth non-hardened path completeness (`bip32_nonhardened_path_pub_commutes`),
   - Arbitrary-depth mixed hardened/non-hardened key-chain invariant (`bip32_mixed_path_completeness`).
3. **Classic BIP-32 Non-Hardened Vulnerability (Parent, Sibling & Subtree Recovery)**:
   - Exact parent-key recovery `k_par = k_i - IL` from `(K_par, c_par)`, index `i`, and leaked
     non-hardened child private key `k_i` (`bip32_nonhardened_parent_key_recovery`),
   - Exact sibling extended private-key recovery for EVERY sibling index `j`
     (`bip32_nonhardened_sibling_key_recovery`),
   - Full non-hardened subtree compromise from one leaked child key (`bip32_nonhardened_subtree_recovery`).
4. **Hardened Derivation & Immunity (ECDLP Reductions, Public-Derivation Failure & Zero-TVD ROM)**:
   - Hardened child public-key identity `[k_i]P = K_par + [IL_hard]P` (`bip32_hardened_child_pubkey`),
   - Universal ECDLP reduction: any public procedure computing hardened `IL = H(c_par, k_par, i)`
     from `(c_par, [k_par]P, i)` for all `k_par` and hash maps yields an exact ECDLP solver
     (`bip32_universal_hardened_deriver_solves_ecdlp`),
   - Left-invertible oracle ECDLP reduction (`bip32_hardened_oracle_solves_ecdlp_of_left_inv`),
   - Hardened public-derivation failure (`bip32_hardened_pub_derivation_fails`) and naive
     parent-recovery failure (`bip32_hardened_naive_recovery_fails`) whenever `IL_hard ≠ IL_pub`,
   - Exact zero-TVD ROM hardened child-leak immunity (`bip32_hardened_leak_zero_tvd_immunity`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace BIP32HDDerivation

open Finset

-- ============================================================================
-- Section 1: Prime-Order Elliptic-Curve Group Core
-- ============================================================================

section GroupCore

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication `[a]Q := a.val • Q` by `a : ZMod r`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  simp [ecMul, ZMod.val_one]

omit [Fact r.Prime] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  have hdiv := Nat.div_add_mod m r
  calc (m % r) • Q = (r * (m / r)) • Q + (m % r) • Q := by
        rw [mul_nsmul, hord, nsmul_zero, zero_add]
    _ = (r * (m / r) + m % r) • Q := (add_nsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  simp only [ecMul, ZMod.val_add]
  rw [nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  simp only [ecMul, ZMod.val_mul]
  rw [nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -ecMul a Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord, ecMul_neg Q hord, ← sub_eq_add_neg]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      simp [ecMul]
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

end GroupCore

-- ============================================================================
-- Section 2: BIP-32 Extended Keys, Non-Hardened Derivation & Key-Chain Completeness
-- ============================================================================

section BIP32Derivation

variable {r : ℕ} [Fact r.Prime]
variable {G C : Type*} [AddCommGroup G]

/-- BIP-32 extended private key (`xprv`): scalar `k : ZMod r` and chain code `c : C`. -/
structure ExtPrivKey (r : ℕ) (C : Type*) where
  k : ZMod r
  c : C
  deriving DecidableEq

/-- BIP-32 extended public key (`xpub`): public curve point `K : G` and chain code `c : C`. -/
structure ExtPubKey (G C : Type*) where
  K : G
  c : C
  deriving DecidableEq

/-- Public projection `xpubOf P (k, c) = ([k]P, c)`. -/
def xpubOf (P : G) (sk : ExtPrivKey r C) : ExtPubKey G C :=
  ⟨ecMul sk.k P, sk.c⟩

/-- BIP-32 non-hardened private child key derivation (`CKDpriv` for index `i < 2^31`):
    `(IL, c_i) = H_pub(c_par, [k_par]P, i)`, `k_i = k_par + IL`. -/
def ckdPrivNonHardened (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (par : ExtPrivKey r C) (i : ℕ) : ExtPrivKey r C :=
  let h := H_pub par.c (ecMul par.k P) i
  ⟨par.k + h.1, h.2⟩

/-- BIP-32 non-hardened public child key derivation (`CKDpub` for index `i < 2^31`):
    `(IL, c_i) = H_pub(c_par, K_par, i)`, `K_i = K_par + [IL]P`. -/
def ckdPubNonHardened (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (par : ExtPubKey G C) (i : ℕ) : ExtPubKey G C :=
  let h := H_pub par.c par.K i
  ⟨par.K + ecMul h.1 P, h.2⟩

/-- BIP-32 hardened private child key derivation (`CKDpriv` for hardened index `i ≥ 2^31`):
    `(IL, c_i) = H_hard(c_par, k_par, i)`, `k_i = k_par + IL`. -/
def ckdPrivHardened (H_hard : C → ZMod r → ℕ → ZMod r × C)
    (par : ExtPrivKey r C) (i : ℕ) : ExtPrivKey r C :=
  let h := H_hard par.c par.k i
  ⟨par.k + h.1, h.2⟩

/-- **Non-Hardened Child Public-Key Derivation Completeness**:
    Deriving the child private key and taking its public key produces the EXACT same extended
    public key `(K_par + [IL]P, c_i)` as deriving directly from the parent `xpub`! -/
theorem bip32_nonhardened_pub_commutes (P : G) (hordP : r • P = 0)
    (H_pub : C → G → ℕ → ZMod r × C) (par : ExtPrivKey r C) (i : ℕ) :
    xpubOf P (ckdPrivNonHardened P H_pub par i) =
    ckdPubNonHardened P H_pub (xpubOf P par) i := by
  unfold xpubOf ckdPrivNonHardened ckdPubNonHardened
  dsimp only
  congr 1
  exact ecMul_add P hordP par.k (H_pub par.c (ecMul par.k P) i).1

/-- Point-level corollary: `[k_i]P = K_par + [IL]P`. -/
theorem bip32_nonhardened_child_point (P : G) (hordP : r • P = 0)
    (H_pub : C → G → ℕ → ZMod r × C) (par : ExtPrivKey r C) (i : ℕ) :
    ecMul (ckdPrivNonHardened P H_pub par i).k P =
    ecMul par.k P + ecMul (H_pub par.c (ecMul par.k P) i).1 P := by
  exact congrArg ExtPubKey.K (bip32_nonhardened_pub_commutes P hordP H_pub par i)

/-- Multi-level non-hardened private derivation along a path `List ℕ`. -/
def ckdPrivPath (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (root : ExtPrivKey r C) : List ℕ → ExtPrivKey r C
  | [] => root
  | i :: rest => ckdPrivPath P H_pub (ckdPrivNonHardened P H_pub root i) rest

/-- Multi-level non-hardened public derivation along a path `List ℕ`. -/
def ckdPubPath (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (root : ExtPubKey G C) : List ℕ → ExtPubKey G C
  | [] => root
  | i :: rest => ckdPubPath P H_pub (ckdPubNonHardened P H_pub root i) rest

/-- **Non-Hardened Key-Chain Completeness (Arbitrary Depth)**:
    For EVERY non-hardened derivation path `path : List ℕ`, public derivation from the root
    `xpub` yields the EXACT extended public key of the privately derived leaf `xprv`! -/
theorem bip32_nonhardened_path_pub_commutes (P : G) (hordP : r • P = 0)
    (H_pub : C → G → ℕ → ZMod r × C) (root : ExtPrivKey r C) (path : List ℕ) :
    xpubOf P (ckdPrivPath P H_pub root path) =
    ckdPubPath P H_pub (xpubOf P root) path := by
  induction path generalizing root with
  | nil => rfl
  | cons i rest ih =>
    simp only [ckdPrivPath, ckdPubPath]
    rw [ih, bip32_nonhardened_pub_commutes P hordP H_pub root i]

/-- Derivation step in a general BIP-32 path (either non-hardened or hardened). -/
inductive DerivationStep where
  | normal (idx : ℕ)
  | hardened (idx : ℕ)

/-- Single step of general BIP-32 private derivation. -/
def ckdStep (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (H_hard : C → ZMod r → ℕ → ZMod r × C) (par : ExtPrivKey r C) :
    DerivationStep → ExtPrivKey r C
  | .normal i => ckdPrivNonHardened P H_pub par i
  | .hardened i => ckdPrivHardened H_hard par i

/-- Tweak scalar `IL` produced at one step of general BIP-32 derivation. -/
def ckdStepTweak (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (H_hard : C → ZMod r → ℕ → ZMod r × C) (par : ExtPrivKey r C) :
    DerivationStep → ZMod r
  | .normal i => (H_pub par.c (ecMul par.k P) i).1
  | .hardened i => (H_hard par.c par.k i).1

/-- Multi-level general BIP-32 private derivation along a mixed normal/hardened path. -/
def ckdMixedPath (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (H_hard : C → ZMod r → ℕ → ZMod r × C) (root : ExtPrivKey r C) :
    List DerivationStep → ExtPrivKey r C
  | [] => root
  | s :: rest => ckdMixedPath P H_pub H_hard (ckdStep P H_pub H_hard root s) rest

/-- Cumulative scalar tweak sum along a mixed normal/hardened BIP-32 path. -/
def ckdMixedTweakSum (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (H_hard : C → ZMod r → ℕ → ZMod r × C) (root : ExtPrivKey r C) :
    List DerivationStep → ZMod r
  | [] => 0
  | s :: rest =>
      ckdStepTweak P H_pub H_hard root s +
      ckdMixedTweakSum P H_pub H_hard (ckdStep P H_pub H_hard root s) rest

/-- **General BIP-32 Mixed Key-Chain Completeness**:
    Along ANY mixed path of hardened and non-hardened steps (e.g. `m/44'/0'/0'/0/7`), the final
    leaf private key equals `root.k + Σ IL_t` and its public key equals `K_root + [Σ IL_t]P`! -/
theorem bip32_mixed_path_completeness (P : G) (hordP : r • P = 0)
    (H_pub : C → G → ℕ → ZMod r × C) (H_hard : C → ZMod r → ℕ → ZMod r × C)
    (root : ExtPrivKey r C) (path : List DerivationStep) :
    let leaf := ckdMixedPath P H_pub H_hard root path
    let tot := ckdMixedTweakSum P H_pub H_hard root path
    leaf.k = root.k + tot ∧ ecMul leaf.k P = ecMul root.k P + ecMul tot P := by
  have hk : (ckdMixedPath P H_pub H_hard root path).k =
      root.k + ckdMixedTweakSum P H_pub H_hard root path := by
    induction path generalizing root with
    | nil => simp [ckdMixedPath, ckdMixedTweakSum]
    | cons s rest ih =>
      simp only [ckdMixedPath, ckdMixedTweakSum]
      rw [ih]
      cases s with
      | normal i =>
        unfold ckdStep ckdStepTweak ckdPrivNonHardened
        dsimp only
        ring
      | hardened i =>
        unfold ckdStep ckdStepTweak ckdPrivHardened
        dsimp only
        ring
  refine ⟨hk, ?_⟩
  rw [hk, ecMul_add P hordP]

end BIP32Derivation

-- ============================================================================
-- Section 3: Classic Non-Hardened Vulnerability — Parent, Sibling & Subtree Recovery
-- ============================================================================

section NonHardenedRecovery

variable {r : ℕ} [Fact r.Prime]
variable {G C : Type*} [AddCommGroup G]

/-- Public-information parent private-key recovery algorithm: given ONLY parent `xpub = (K_par, c_par)`,
    non-hardened child index `i`, and leaked child private scalar `k_i`, computes `k_i - IL`. -/
def recoverParentKey (H_pub : C → G → ℕ → ZMod r × C)
    (xpub : ExtPubKey G C) (i : ℕ) (k_i : ZMod r) : ZMod r :=
  k_i - (H_pub xpub.c xpub.K i).1

/-- Full parent extended private key recovered from `(xpub, i, k_i)`. -/
def recoverParentExtPriv (H_pub : C → G → ℕ → ZMod r × C)
    (xpub : ExtPubKey G C) (i : ℕ) (k_i : ZMod r) : ExtPrivKey r C :=
  ⟨recoverParentKey H_pub xpub i k_i, xpub.c⟩

/-- Sibling extended private key recovery algorithm for any sibling index `j`. -/
def recoverSiblingExtPriv (H_pub : C → G → ℕ → ZMod r × C)
    (xpub : ExtPubKey G C) (i : ℕ) (k_i : ZMod r) (j : ℕ) : ExtPrivKey r C :=
  let k_par := recoverParentKey H_pub xpub i k_i
  let h_j := H_pub xpub.c xpub.K j
  ⟨k_par + h_j.1, h_j.2⟩

/-- **Exact Non-Hardened Parent-Key Recovery**:
    Given ONLY the parent `xpub = (K_par, c_par)`, index `i`, and leaked non-hardened child
    private key `k_i`, `recoverParentKey` recovers `par.k` EXACTLY (and `recoverParentExtPriv`
    recovers the entire parent `xprv`, matching `K_par`)! -/
theorem bip32_nonhardened_parent_key_recovery (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (par : ExtPrivKey r C) (i : ℕ) :
    let xpub := xpubOf P par
    let child := ckdPrivNonHardened P H_pub par i
    recoverParentKey H_pub xpub i child.k = par.k ∧
    recoverParentExtPriv H_pub xpub i child.k = par ∧
    ecMul (recoverParentKey H_pub xpub i child.k) P = xpub.K := by
  dsimp only [recoverParentKey, recoverParentExtPriv, xpubOf, ckdPrivNonHardened]
  have hrec : par.k + (H_pub par.c (ecMul par.k P) i).1 - (H_pub par.c (ecMul par.k P) i).1 = par.k := by
    ring
  refine ⟨hrec, ?_, ?_⟩
  · cases par; simp only [hrec]
  · rw [hrec]

/-- **Exact Non-Hardened Sibling-Key Recovery**:
    From parent `xpub`, index `i`, and one leaked non-hardened child private key `k_i`, the
    attacker deterministically recovers EVERY sibling extended private key `j : ℕ` (both
    `k_j = k_par + H_pub(c_par, K_par, j).1` and chain code `c_j`) and its public key `K_j`! -/
theorem bip32_nonhardened_sibling_key_recovery (P : G) (hordP : r • P = 0)
    (H_pub : C → G → ℕ → ZMod r × C) (par : ExtPrivKey r C) (i j : ℕ) :
    let xpub := xpubOf P par
    let child_i := ckdPrivNonHardened P H_pub par i
    let sib_j := ckdPrivNonHardened P H_pub par j
    recoverSiblingExtPriv H_pub xpub i child_i.k j = sib_j ∧
    xpubOf P (recoverSiblingExtPriv H_pub xpub i child_i.k j) = ckdPubNonHardened P H_pub xpub j := by
  have hpar := (bip32_nonhardened_parent_key_recovery P H_pub par i).1
  have heq : recoverSiblingExtPriv H_pub (xpubOf P par) i (ckdPrivNonHardened P H_pub par i).k j =
      ckdPrivNonHardened P H_pub par j := by
    unfold recoverSiblingExtPriv
    dsimp only
    rw [hpar]
    rfl
  refine ⟨heq, ?_⟩
  rw [heq]
  exact bip32_nonhardened_pub_commutes P hordP H_pub par j

/-- **Full Non-Hardened Subtree Compromise**:
    Recovering `par` from one leaked non-hardened child key `(i, k_i)` and parent `xpub`
    recovers EVERY descendant extended private key along ANY non-hardened path `subpath`! -/
theorem bip32_nonhardened_subtree_recovery (P : G) (H_pub : C → G → ℕ → ZMod r × C)
    (par : ExtPrivKey r C) (i : ℕ) (subpath : List ℕ) :
    let xpub := xpubOf P par
    let child_i := ckdPrivNonHardened P H_pub par i
    let par_rec := recoverParentExtPriv H_pub xpub i child_i.k
    ckdPrivPath P H_pub par_rec subpath = ckdPrivPath P H_pub par subpath := by
  dsimp only
  rw [(bip32_nonhardened_parent_key_recovery P H_pub par i).2.1]

end NonHardenedRecovery

-- ============================================================================
-- Section 4: Hardened Derivation & Hardened-Derivation Immunity
-- ============================================================================

section HardenedImmunity

variable {r : ℕ} [Fact r.Prime]
variable {G C : Type*} [AddCommGroup G]

/-- **Hardened Child Public-Key Relation**:
    For hardened derivation `k_i = k_par + H_hard(c_par, k_par, i).1`, the child public key
    satisfies `[k_i]P = K_par + [IL_hard]P`. -/
theorem bip32_hardened_child_pubkey (P : G) (hordP : r • P = 0)
    (H_hard : C → ZMod r → ℕ → ZMod r × C) (par : ExtPrivKey r C) (i : ℕ) :
    ecMul (ckdPrivHardened H_hard par i).k P =
    ecMul par.k P + ecMul (H_hard par.c par.k i).1 P := by
  unfold ckdPrivHardened
  dsimp only
  exact ecMul_add P hordP par.k (H_hard par.c par.k i).1

omit [Fact r.Prime] in
/-- **Hardened Public-Derivation Reduction to ECDLP (Universal Deriver)**:
    Suppose `PubHardDerive` is ANY public procedure that, given a hardened hash oracle `H_hard`,
    chain code `c`, parent public key `K = [k]P`, and index `i`, computes `IL = (H_hard c k i).1`
    for all `H_hard` and all `k : ZMod r`.
    Then instantiating `H_hard` with the identity-tweak oracle `(c, k, i) ↦ (k, c)` directly
    constructs an **exact ECDLP solver** recovering `k` from `[k]P` for EVERY `k : ZMod r`! -/
theorem bip32_universal_hardened_deriver_solves_ecdlp (P : G) (c₀ : C) (i₀ : ℕ)
    (PubHardDerive : (C → ZMod r → ℕ → ZMod r × C) → C → G → ℕ → ZMod r)
    (hspec : ∀ (H_hard : C → ZMod r → ℕ → ZMod r × C) (c : C) (k : ZMod r) (i : ℕ),
      PubHardDerive H_hard c (ecMul k P) i = (H_hard c k i).1) :
    ∃ dlogSolver : G → ZMod r,
      (∀ k : ZMod r, dlogSolver (ecMul k P) = k) ∧
      (∀ k : ZMod r, ecMul (dlogSolver (ecMul k P)) P = ecMul k P) := by
  let H_id : C → ZMod r → ℕ → ZMod r × C := fun c k _ => (k, c)
  refine ⟨fun Q => PubHardDerive H_id c₀ Q i₀, ?_, ?_⟩
  · intro k
    simpa [H_id] using hspec H_id c₀ k i₀
  · intro k
    dsimp only
    have hk : PubHardDerive H_id c₀ (ecMul k P) i₀ = k := by
      simpa [H_id] using hspec H_id c₀ k i₀
    rw [hk]

omit [Fact r.Prime] in
/-- **Hardened Public-Derivation Reduction to ECDLP (Fixed Left-Invertible Hash Oracle)**:
    For ANY fixed hardened hash function `H_hard` and `(c, i)` whose scalar output `k ↦ (H_hard c k i).1`
    admits a left inverse `H_inv`, ANY public procedure `f : G → ZMod r` computing
    `f ([k]P) = (H_hard c k i).1` for all `k` immediately yields an **exact ECDLP solver**
    `Q ↦ H_inv (f Q)` recovering `k` from `[k]P`! -/
theorem bip32_hardened_oracle_solves_ecdlp_of_left_inv (P : G)
    (H_hard : C → ZMod r → ℕ → ZMod r × C) (c : C) (i : ℕ)
    (H_inv : ZMod r → ZMod r) (hinv : ∀ k : ZMod r, H_inv (H_hard c k i).1 = k)
    (f : G → ZMod r) (hf : ∀ k : ZMod r, f (ecMul k P) = (H_hard c k i).1) :
    ∀ k : ZMod r, H_inv (f (ecMul k P)) = k ∧ ecMul (H_inv (f (ecMul k P))) P = ecMul k P := by
  intro k
  have hk : H_inv (f (ecMul k P)) = k := by rw [hf k, hinv k]
  exact ⟨hk, by rw [hk]⟩

/-- **Hardened Public Derivation Failure**:
    Attempting non-hardened public derivation `ckdPubNonHardened` on a hardened child fails to
    match the hardened child public key `[k_i]P` whenever `IL_hard ≠ IL_pub`! -/
theorem bip32_hardened_pub_derivation_fails (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (H_pub : C → G → ℕ → ZMod r × C) (H_hard : C → ZMod r → ℕ → ZMod r × C)
    (par : ExtPrivKey r C) (i : ℕ)
    (hne : (H_hard par.c par.k i).1 ≠ (H_pub par.c (ecMul par.k P) i).1) :
    (ckdPubNonHardened P H_pub (xpubOf P par) i).K ≠
    ecMul (ckdPrivHardened H_hard par i).k P := by
  rw [bip32_hardened_child_pubkey P hordP H_hard par i]
  unfold ckdPubNonHardened xpubOf
  dsimp only
  intro heq
  have hpt : ecMul (H_pub par.c (ecMul par.k P) i).1 P = ecMul (H_hard par.c par.k i).1 P :=
    add_left_cancel heq
  exact hne (ecMul_injective P hordP hP hpt).symm

/-- **Hardened Naive Parent-Key Recovery Failure**:
    Subtracting the public tweak `IL_pub` from a leaked hardened child private key `k_hard`
    does NOT recover `par.k` whenever `IL_hard ≠ IL_pub`! -/
theorem bip32_hardened_naive_recovery_fails (P : G)
    (H_pub : C → G → ℕ → ZMod r × C) (H_hard : C → ZMod r → ℕ → ZMod r × C)
    (par : ExtPrivKey r C) (i : ℕ)
    (hne : (H_hard par.c par.k i).1 ≠ (H_pub par.c (ecMul par.k P) i).1) :
    recoverParentKey H_pub (xpubOf P par) i (ckdPrivHardened H_hard par i).k ≠ par.k := by
  unfold recoverParentKey xpubOf ckdPrivHardened
  dsimp only
  intro heq
  apply hne
  linear_combination heq

/-- **Exact Zero-TVD ROM Hardened Child-Leak Immunity**:
    Because hardened derivation feeds the secret scalar `k_par` into the hash oracle, an
    adversary holding ONLY `(K_par, c_par)` cannot evaluate `IL_hard` without knowing `k_par`;
    modeled as a uniform random-oracle output `u ∈ ZMod r`, the leaked hardened child private
    key `k_par + u` has IDENTICAL distribution (exact statistical distance `0` in `ℚ`) for ANY
    two candidate parent keys `k_par, k_par' : ZMod r` and ANY distinguisher `D : ZMod r → Bool`! -/
theorem bip32_hardened_leak_zero_tvd_immunity (k_par k_par' : ZMod r) (D : ZMod r → Bool) :
    |(((Finset.univ.filter (fun u : ZMod r => D (k_par + u) = true)).card : ℚ) / (r : ℚ)) -
     (((Finset.univ.filter (fun u : ZMod r => D (k_par' + u) = true)).card : ℚ) / (r : ℚ))| = 0 := by
  have hcard :
      (Finset.univ.filter (fun u : ZMod r => D (k_par + u) = true)).card =
      (Finset.univ.filter (fun u : ZMod r => D (k_par' + u) = true)).card := by
    refine Finset.card_bij (fun u _ => u + (k_par - k_par')) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have harg : k_par' + (u + (k_par - k_par')) = k_par + u := by ring
      rw [harg]; exact hu
    · intro a _ b _ heq; exact add_right_cancel heq
    · intro u' hu'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
      refine ⟨u' - (k_par - k_par'), ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have harg : k_par + (u' - (k_par - k_par')) = k_par' + u' := by ring
      rw [harg]; exact hu'
  rw [hcard, sub_self, abs_zero]

end HardenedImmunity

end BIP32HDDerivation
