import Mathlib

/-!
# T-7984 companion: BIP-32 non-hardened CKD homomorphism and parent-key recovery

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the BIP-32 HMAC-SHA512 CKDpriv/CKDpub derivation verifier:

1. `bip32_child_priv_homomorphism`: adding the HMAC-SHA512 left-half scalar
   `I_L` to a parent private key corresponds on the curve to adding
   `I_L • G` to the parent public key.
2. `bip32_parent_recovery`: if `d_child = d_parent + I_L`, then
   `d_parent = d_child - I_L` (single-hop xpub leakage attack).
3. `bip32_multihop_recovery`: for a list of hop tweaks `I_L`, if
   `d_leaf = d_root + sum(ils)`, then `d_root = d_leaf - sum(ils)`
   (multi-hop non-hardened compromise).
4. `secp256k1_j0_endomorphism`: cube-root endomorphism on `y^2 = x^3 + 7`.
-/

namespace BIP32Derivation

section Homomorphism

variable {G : Type*} [AddCommGroup G]

/-- BIP-32 non-hardened child key homomorphism: if `P_par = d_par • G`, then
the child public key `P_par + I_L • G` equals `(d_par + I_L) • G`. -/
theorem bip32_child_priv_homomorphism (Ggen P_par : G) (d_par il : ℤ)
    (hpar : P_par = d_par • Ggen) :
    P_par + il • Ggen = (d_par + il) • Ggen := by
  rw [hpar, add_smul]

/-- Single-hop non-hardened parent-key recovery:
`d_child = d_par + I_L -> d_par = d_child - I_L`. -/
theorem bip32_parent_recovery (d_parent d_child il : ℤ)
    (h : d_child = d_parent + il) :
    d_parent = d_child - il := by
  linarith

/-- Sum-of-tweaks folded leaf relation over an arbitrary list of hop `I_L`
values: `d_leaf = d_root + ils.sum`. -/
def deriveKey (d_root : ℤ) (ils : List ℤ) : ℤ :=
  ils.foldl (fun acc t => acc + t) d_root

/-- Closed form of additive BIP-32 derivation. -/
theorem deriveKey_eq_add_sum (ils : List ℤ) :
    ∀ d_root : ℤ, deriveKey d_root ils = d_root + ils.sum := by
  induction ils with
  | nil =>
      intro d_root
      simp [deriveKey]
  | cons t rest ih =>
      intro d_root
      simp only [deriveKey, List.foldl_cons, List.sum_cons]
      have h := ih (d_root + t)
      dsimp only [deriveKey] at h
      rw [h]
      ring

/-- **Multi-hop non-hardened root-key recovery**: if
`d_leaf = deriveKey d_root ils` (equivalently `d_leaf = d_root + ils.sum`),
then `d_root = d_leaf - ils.sum`. -/
theorem bip32_multihop_recovery (d_root d_leaf : ℤ) (ils : List ℤ)
    (h : d_leaf = deriveKey d_root ils) :
    d_root = d_leaf - ils.sum := by
  rw [h, deriveKey_eq_add_sum]
  ring

/-- Group-level multi-hop recovery packaging: once the scalar root key is
recovered as `d_leaf - ils.sum`, it evaluates to the root public key. -/
theorem bip32_multihop_public_recovery (Ggen P_root : G) (d_root d_leaf : ℤ)
    (ils : List ℤ) (hroot : P_root = d_root • Ggen)
    (hrec : d_root = d_leaf - ils.sum) :
    (d_leaf - ils.sum) • Ggen = P_root := by
  rw [← hrec, hroot]

end Homomorphism

section Secp256k1

/-- secp256k1 `j = 0` curve endomorphism `(x,y) -> (β*x,y)` preservation. -/
theorem secp256k1_j0_endomorphism {R : Type*} [CommRing R] (β x y : R)
    (hβ : β ^ 3 = 1) (hpt : y ^ 2 = x ^ 3 + 7) :
    y ^ 2 = (β * x) ^ 3 + 7 := by
  rw [mul_pow, hβ, one_mul]
  exact hpt

end Secp256k1

end BIP32Derivation
