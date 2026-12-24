import Mathlib

/-!
# T-8045 (J0-ECDSA-Ecrecover.2): Lean 4 Formalization of secp256k1 `ecrecover`,
# Malleable-Twin Exact Same-Key Recovery, EIP-2 Low-`s` Threshold, and Nonce Reuse

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. `ecrecover_formula`: over any prime-order `ZMod r`-module `E`, when `Q = d • G`,
   `R = k • G`, `Rx ≠ 0`, and `k * s = z + Rx * d`,
   `(Rx⁻¹ * s) • R - (Rx⁻¹ * z) • G = Q`.
2. `ecrecover_malleable_twin`: flipping `(R, s) ↦ (-R, -s)` recovers the EXACT
   same public key `Q`: `(Rx⁻¹ * (-s)) • (-R) - (Rx⁻¹ * z) • G = Q`.
3. `eip2_low_s_rejects_twin`: for any odd prime `r` (`r % 2 = 1`) and nonzero
   `s : ZMod r`, `s.val ≤ (r - 1) / 2 ↔ ¬ ((-s).val ≤ (r - 1) / 2)`.
4. `secp256k1_eip2_half_order`: exact verification of secp256k1's EIP-2 threshold
   `(r - 1) / 2 = 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0`.
5. `nonce_reuse_full_recovery`: exact recovery of both `k` and `d` in `ZMod r`
   from two signatures sharing nonce `k` with `s1 ≠ s2` and `Rx ≠ 0`.
-/

namespace Eip2Ecrecover

section EcrecoverAndTwin

variable {r : ℕ} [Fact r.Prime]
variable {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **ECDSA `ecrecover` soundness**:
`Q = [Rx⁻¹]([s]R - [z]G)` equals `[d]G` whenever `k * s = z + Rx * d` and `Rx ≠ 0`. -/
theorem ecrecover_formula (G : E) (d k z Rx s : ZMod r)
    (hRx : Rx ≠ 0) (hsig : k * s = z + Rx * d) :
    (Rx⁻¹ * s) • (k • G) - (Rx⁻¹ * z) • G = d • G := by
  rw [smul_smul, ← sub_smul]
  have hcoeff : Rx⁻¹ * s * k - Rx⁻¹ * z = d := by
    have hmul : Rx⁻¹ * Rx = 1 := inv_mul_cancel₀ hRx
    calc
      Rx⁻¹ * s * k - Rx⁻¹ * z = Rx⁻¹ * (k * s - z) := by ring
      _ = Rx⁻¹ * ((z + Rx * d) - z) := by rw [hsig]
      _ = (Rx⁻¹ * Rx) * d := by ring
      _ = 1 * d := by rw [hmul]
      _ = d := one_mul d
  rw [hcoeff]

/-- **Malleable-twin `ecrecover` invariance**:
flipping `(R, s) ↦ (-R, -s)` (corresponding to `(s, v) ↦ (r - s, 1 - v)`) recovers
the EXACT same public key `Q = d • G`. -/
theorem ecrecover_malleable_twin (G : E) (d k z Rx s : ZMod r)
    (hRx : Rx ≠ 0) (hsig : k * s = z + Rx * d) :
    (Rx⁻¹ * (-s)) • (-(k • G)) - (Rx⁻¹ * z) • G = d • G := by
  have hflip : (Rx⁻¹ * (-s)) • (-(k • G)) = (Rx⁻¹ * s) • (k • G) := by
    rw [smul_neg, mul_neg, neg_smul, neg_neg]
  rw [hflip]
  exact ecrecover_formula G d k z Rx s hRx hsig

/-- **EIP-2 / BIP-62 low-`s` rejection of the malleable twin**:
for any odd prime `r` and nonzero `s : ZMod r`, `s.val ≤ (r - 1) / 2` holds
if and only if `(-s).val ≤ (r - 1) / 2` fails. -/
theorem eip2_low_s_rejects_twin (hr_odd : r % 2 = 1) (s : ZMod r) (hs : s ≠ 0) :
    s.val ≤ (r - 1) / 2 ↔ ¬ ((-s).val ≤ (r - 1) / 2) := by
  have hr_pos : 0 < r := (Fact.out : r.Prime).pos
  have : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
  have hs_pos : 0 < s.val := by
    by_contra h0
    exact hs ((ZMod.val_eq_zero s).mp (by omega))
  have hs_lt : s.val < r := s.val_lt
  have hneg_val : (-s).val = r - s.val := by
    rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Exact nonce-reuse recovery in `ZMod r`**:
two signatures `(Rx, s1)` on `z1` and `(Rx, s2)` on `z2` sharing nonce `k`
with `s1 ≠ s2` and `Rx ≠ 0` uniquely determine `k` and the private key `d`. -/
theorem nonce_reuse_full_recovery (k d Rx z1 z2 s1 s2 : ZMod r)
    (hsig1 : k * s1 = z1 + Rx * d)
    (hsig2 : k * s2 = z2 + Rx * d)
    (hsdiff : s1 ≠ s2) (hRx : Rx ≠ 0) :
    k = (z1 - z2) * (s1 - s2)⁻¹ ∧
    d = Rx⁻¹ * (s1 * ((z1 - z2) * (s1 - s2)⁻¹) - z1) := by
  have hsub_ne : s1 - s2 ≠ 0 := sub_ne_zero.mpr hsdiff
  have hk : k = (z1 - z2) * (s1 - s2)⁻¹ := by
    have hdiff : k * (s1 - s2) = z1 - z2 := by linear_combination hsig1 - hsig2
    calc
      k = k * 1 := (mul_one k).symm
      _ = k * ((s1 - s2) * (s1 - s2)⁻¹) := by rw [mul_inv_cancel₀ hsub_ne]
      _ = (k * (s1 - s2)) * (s1 - s2)⁻¹ := by ring
      _ = (z1 - z2) * (s1 - s2)⁻¹ := by rw [hdiff]
  refine ⟨hk, ?_⟩
  rw [← hk]
  have hmul : Rx⁻¹ * Rx = 1 := inv_mul_cancel₀ hRx
  calc
    d = 1 * d := (one_mul d).symm
    _ = (Rx⁻¹ * Rx) * d := by rw [hmul]
    _ = Rx⁻¹ * ((z1 + Rx * d) - z1) := by ring
    _ = Rx⁻¹ * (k * s1 - z1) := by rw [← hsig1]
    _ = Rx⁻¹ * (s1 * k - z1) := by ring

end EcrecoverAndTwin

section Secp256k1Constants

/-- Exact EIP-2 / BIP-62 secp256k1 low-`s` threshold `(r - 1) / 2`:
`r = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141`,
`(r - 1) / 2 = 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0`. -/
theorem secp256k1_eip2_half_order :
    let r : ℕ := 115792089237316195423570985008687907852837564279074904382605163141518161494337
    let half_r : ℕ := 57896044618658097711785492504343953926418782139537452191302581570759080747168
    r % 2 = 1 ∧ (r - 1) / 2 = half_r ∧ 2 * half_r + 1 = r := by
  norm_num

end Secp256k1Constants

end Eip2Ecrecover
