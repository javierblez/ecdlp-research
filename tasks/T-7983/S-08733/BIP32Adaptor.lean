import Mathlib

/-!
# T-7983: BIP-32 Additive Homomorphism, Multi-Hop Non-Hardened Compromise, and Schnorr Adaptor Signatures

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) covering:
1. `deriveKey` & `derivePub`: arbitrary-depth BIP-32 non-hardened private/public key derivation
   along a tweak chain `tweaks : List ℤ` over any `[AddCommGroup G]`.
2. `bip32_deriveKey_eq_add_sum` & `bip32_chain_homomorphism`:
   `derivePub G_gen (d0 • G_gen) tweaks = (deriveKey d0 tweaks) • G_gen`.
3. `bip32_nonhardened_parent_recovery`: single-hop parent private key recovery from a leaked
   child private key and non-hardened tweak `t`.
4. `bip32_multihop_nonhardened_compromise` & `bip32_multihop_group_compromise`:
   if `r ∣ (d_leaf - deriveKey d0 tweaks)` (or `d_leaf • G_gen = derivePub G_gen (d0 • G_gen) tweaks`
   in an exact order-`r` group), then `r ∣ (d0 - (d_leaf - tweaks.sum))` — a single leaked
   leaf key plus the public tweak chain recovers the root secret key modulo `r`.
5. `adaptor_sig_complete_and_extract` & `adaptor_sig_extract_group`:
   Schnorr adaptor pre-signature verification, adaptation to a valid Schnorr signature on `R + T`,
   exact algebraic & modular witness extraction `t = s - s' (mod r)`, and group-level extraction
   `(s - s') • G_gen = T`.
6. `adaptor_atomic_swap_transfer`: two-party atomic swap witness transfer across shared `T`.
7. `j0_secp256k1_cm_endomorphism`: cube-root endomorphism `(β * x, y)` preserves `y^2 = x^3 + 7`.
-/

namespace BIP32Adaptor

section BIP32Derivation

variable {G : Type*} [AddCommGroup G]

/-- Recursive BIP-32 private key derivation along a list of additive tweaks:
`d_{i+1} = d_i + t_i`. -/
def deriveKey (d0 : ℤ) (tweaks : List ℤ) : ℤ :=
  tweaks.foldl (fun acc t => acc + t) d0

/-- Recursive BIP-32 non-hardened public key derivation along the same tweak list:
`P_{i+1} = P_i + t_i • G_gen`. -/
def derivePub (G_gen : G) (P0 : G) (tweaks : List ℤ) : G :=
  tweaks.foldl (fun P t => P + t • G_gen) P0

/-- Closed form of `deriveKey`: `deriveKey d0 tweaks = d0 + tweaks.sum`. -/
theorem bip32_deriveKey_eq_add_sum (tweaks : List ℤ) :
    ∀ d0 : ℤ, deriveKey d0 tweaks = d0 + tweaks.sum := by
  induction tweaks with
  | nil =>
      intro d0
      simp [deriveKey]
  | cons t rest ih =>
      intro d0
      simp only [deriveKey, List.foldl_cons, List.sum_cons]
      have h := ih (d0 + t)
      dsimp only [deriveKey] at h
      rw [h]
      ring

/-- **BIP-32 additive chain homomorphism**: deriving a public key along `tweaks` from
`P0 = d0 • G_gen` yields the exact public key `(deriveKey d0 tweaks) • G_gen`. -/
theorem bip32_chain_homomorphism (G_gen : G) (tweaks : List ℤ) :
    ∀ d0 : ℤ, derivePub G_gen (d0 • G_gen) tweaks = (deriveKey d0 tweaks) • G_gen := by
  induction tweaks with
  | nil =>
      intro d0
      simp [derivePub, deriveKey]
  | cons t rest ih =>
      intro d0
      simp only [derivePub, deriveKey, List.foldl_cons]
      rw [← add_smul]
      exact ih (d0 + t)

/-- **Single-hop non-hardened parent recovery**: if `r ∣ (d_child - (d_parent + t))`,
then `r ∣ (d_parent - (d_child - t))`. -/
theorem bip32_nonhardened_parent_recovery (r d_parent d_child t : ℤ)
    (h : r ∣ (d_child - (d_parent + t))) :
    r ∣ (d_parent - (d_child - t)) := by
  rcases h with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  linear_combination -hq

/-- **Multi-hop non-hardened root-key compromise**: if a leaked leaf secret key `d_leaf`
satisfies `r ∣ (d_leaf - deriveKey d0 tweaks)`, then `r ∣ (d0 - (d_leaf - tweaks.sum))` —
recovering the root key `d0` modulo `r` from one leaf key and the public tweak chain. -/
theorem bip32_multihop_nonhardened_compromise (r d0 d_leaf : ℤ) (tweaks : List ℤ)
    (h : r ∣ (d_leaf - deriveKey d0 tweaks)) :
    r ∣ (d0 - (d_leaf - tweaks.sum)) := by
  rw [bip32_deriveKey_eq_add_sum] at h
  rcases h with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  linear_combination -hq

/-- **Group-level multi-hop non-hardened compromise**: in an exact order-`r` group
(`∀ m : ℤ, m • G_gen = 0 ↔ r ∣ m`), if `d_leaf • G_gen = derivePub G_gen (d0 • G_gen) tweaks`,
then `r ∣ (d0 - (d_leaf - tweaks.sum))` and `(d_leaf - tweaks.sum) • G_gen = d0 • G_gen`. -/
theorem bip32_multihop_group_compromise (G_gen : G) (r d0 d_leaf : ℤ) (tweaks : List ℤ)
    (hord : ∀ m : ℤ, m • G_gen = 0 ↔ r ∣ m)
    (hpub : d_leaf • G_gen = derivePub G_gen (d0 • G_gen) tweaks) :
    r ∣ (d0 - (d_leaf - tweaks.sum)) ∧ (d_leaf - tweaks.sum) • G_gen = d0 • G_gen := by
  rw [bip32_chain_homomorphism] at hpub
  have hzero : (d_leaf - deriveKey d0 tweaks) • G_gen = 0 := by
    rw [sub_smul, hpub, sub_self]
  have hdvd : r ∣ (d_leaf - deriveKey d0 tweaks) := (hord _).mp hzero
  have hcomp := bip32_multihop_nonhardened_compromise r d0 d_leaf tweaks hdvd
  refine ⟨hcomp, ?_⟩
  have hsum : (d_leaf - tweaks.sum - d0) • G_gen = 0 := by
    rw [hord]
    rcases hcomp with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    linear_combination -hq
  rw [sub_smul, sub_eq_zero] at hsum
  exact hsum

end BIP32Derivation

section SchnorrAdaptor

variable {G : Type*} [AddCommGroup G]

/-- **Schnorr adaptor signature completeness, adaptation, and exact witness extraction**:
with public key `P = d • G_gen`, nonce commitment `R = k • G_gen`, adaptor point `T = t • G_gen`,
pre-signature `s' = k + e * d`, and adapted signature `s = s' + t`:
  1. Pre-signature equation: `s' • G_gen = R + e • P` and `s' • G_gen + T = (R + T) + e • P`;
  2. Completed Schnorr signature equation: `s • G_gen = (R + T) + e • P`;
  3. Exact witness extraction: `s - s' = t`, and for any `s_pub` with `r ∣ (s_pub - (s' + t))`,
     `r ∣ (t - (s_pub - s'))`. -/
theorem adaptor_sig_complete_and_extract (G_gen : G) (r d k t e s_pub : ℤ)
    (hpub : r ∣ (s_pub - ((k + e * d) + t))) :
    let P := d • G_gen
    let R := k • G_gen
    let T := t • G_gen
    let s' := k + e * d
    let s := s' + t
    s' • G_gen = R + e • P ∧
    s' • G_gen + T = (R + T) + e • P ∧
    s • G_gen = (R + T) + e • P ∧
    s - s' = t ∧
    r ∣ (t - (s_pub - s')) := by
  dsimp only
  have h1 : (k + e * d) • G_gen = k • G_gen + e • (d • G_gen) := by
    rw [add_smul, smul_smul]
  have h2 : (k + e * d) • G_gen + t • G_gen = (k • G_gen + t • G_gen) + e • (d • G_gen) := by
    rw [h1]
    abel
  have h3 : (k + e * d + t) • G_gen = (k • G_gen + t • G_gen) + e • (d • G_gen) := by
    rw [add_smul, h1]
    abel
  have h4 : (k + e * d + t) - (k + e * d) = t := by ring
  have h5 : r ∣ (t - (s_pub - (k + e * d))) := by
    rcases hpub with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    linear_combination -hq
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Group-level adaptor witness extraction**: from any valid pre-signature
`s' • G_gen = R + e • P` and completed signature `s • G_gen = (R + T) + e • P`,
`(s - s') • G_gen = T`; in an exact order-`r` group with `T = t • G_gen`, `r ∣ (t - (s - s'))`. -/
theorem adaptor_sig_extract_group (G_gen P R T : G) (r t e s' s : ℤ)
    (hord : ∀ m : ℤ, m • G_gen = 0 ↔ r ∣ m)
    (hT : T = t • G_gen)
    (hpre : s' • G_gen = R + e • P)
    (hcomp : s • G_gen = (R + T) + e • P) :
    (s - s') • G_gen = T ∧ r ∣ (t - (s - s')) := by
  have hgrp : (s - s') • G_gen = T := by
    rw [sub_smul, hcomp, hpre]
    abel
  refine ⟨hgrp, ?_⟩
  have hzero : (t - (s - s')) • G_gen = 0 := by
    rw [sub_smul, hgrp, ← hT, sub_self]
  exact (hord _).mp hzero

/-- **Two-party adaptor atomic swap transfer**: if Party A's pre-signature `sA'` and published
completed signature `sA` satisfy `sA' • G_gen = RA + eA • PA` and `sA • G_gen = (RA + T) + eA • PA`,
and Party B holds valid pre-signature `sB' • G_gen = RB + eB • PB` for the same adaptor point `T`,
then `sB = sB' + (sA - sA')` is a valid completed Schnorr signature `(RB + T) + eB • PB`. -/
theorem adaptor_atomic_swap_transfer (G_gen PA PB RA RB T : G) (eA eB sA' sA sB' : ℤ)
    (hpreA : sA' • G_gen = RA + eA • PA)
    (hcompA : sA • G_gen = (RA + T) + eA • PA)
    (hpreB : sB' • G_gen = RB + eB • PB) :
    (sB' + (sA - sA')) • G_gen = (RB + T) + eB • PB := by
  have hT : (sA - sA') • G_gen = T := by
    rw [sub_smul, hcompA, hpreA]
    abel
  rw [add_smul, hpreB, hT]
  abel

end SchnorrAdaptor

section Secp256k1CM

/-- **secp256k1 (`j = 0`, `y^2 = x^3 + 7`) CM endomorphism invariance**:
if `β^3 = 1`, then `(β * x, y)` preserves `y^2 = x^3 + 7`. -/
theorem j0_secp256k1_cm_endomorphism {R : Type*} [CommRing R] (β x y : R)
    (hβ : β ^ 3 = 1) (hpt : y ^ 2 = x ^ 3 + 7) :
    y ^ 2 = (β * x) ^ 3 + 7 := by
  rw [mul_pow, hβ, one_mul]
  exact hpt

end Secp256k1CM

end BIP32Adaptor
