import Mathlib

/-!
# T-8044 (J0-ECDSA-Ecrecover.1): Lean 4 Formalization of ECDSA `ecrecover`,
# BIP-62 Low-`s` Uniqueness, and End-to-End Nonce-Reuse Key Extraction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. `ecdsa_pubkey_recovery` & `ecdsa_verify_sound`:
   Over any prime-order scalar field `ZMod r` (`[Fact r.Prime]`) and any
   `ZMod r`-module (e.g., a prime-order elliptic-curve subgroup `E[r]` with
   base point `G`, public key `Q = d • G`, nonce point `R = k • G`), if
   `k * s = z + Rx * d` and `Rx ≠ 0`, then:
   - `ecrecover` recovers the exact public key:
     `(Rx⁻¹ * s) • R - (Rx⁻¹ * z) • G = Q`, and
   - if `s ≠ 0`, standard ECDSA verification recovers the nonce point:
     `(s⁻¹ * z) • G + (s⁻¹ * Rx) • Q = R`.
2. `ecdsa_malleability_low_s`:
   For any odd prime `r` (`r % 2 = 1`), nonzero `s : ZMod r`, and signing equation
   `k * s = z + Rx * d`:
   - Malleability: `(-k) * (-s) = z + Rx * d` (negating `s` corresponds to negating `R`
     with identical `x`-coordinate `Rx` on short Weierstrass curves);
   - BIP-62 low-`s` uniqueness: `s.val + (-s).val = r`, `s ≠ -s`, and **exactly one**
     of `s` and `-s` lies in the canonical low-`s` half `[1, r / 2]`;
   - `normalizeLowS s` always lies in the low-`s` half and is idempotent.
3. `ecdsa_nonce_reuse_extract`:
   Over `ℤ`, from two signatures sharing nonce `k` (`r ∣ (k * s1 - (z1 + Rx * d))`,
   `r ∣ (k * s2 - (z2 + Rx * d))`) with `r ∣ ((s1 - s2) * uInv - 1)`, proves
   `r ∣ ((z1 - z2) * uInv - k)`.
4. `ecdsa_nonce_reuse_key_recovery` & `ecdsa_nonce_reuse_key_recovery_zmod`:
   Chains `ecdsa_nonce_reuse_extract` with `r ∣ (Rx * RInv - 1)` to prove exact
   end-to-end private-key recovery:
   `r ∣ (RInv * (s1 * ((z1 - z2) * uInv) - z1) - d)`.
-/

namespace J0EcdsaEcrecover

section PubkeyRecovery

variable {r : ℕ} [Fact r.Prime]
variable {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **ECDSA `ecrecover` public-key recovery theorem**:
given base point `G`, public key `Q = d • G`, nonce point `R = k • G`,
message hash `z`, nonzero `Rx : ZMod r`, and signing equation `k * s = z + Rx * d`,
the Ethereum/SEC1 `ecrecover` formula `(Rx⁻¹ * s) • R - (Rx⁻¹ * z) • G` equals `Q`. -/
theorem ecdsa_pubkey_recovery (G : E) (d k z Rx s : ZMod r)
    (hRx : Rx ≠ 0) (hsig : k * s = z + Rx * d) :
    let Q := d • G
    let R := k • G
    (Rx⁻¹ * s) • R - (Rx⁻¹ * z) • G = Q := by
  intro Q R
  dsimp only [Q, R]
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

/-- **ECDSA verification completeness**:
under the signing equation `k * s = z + Rx * d` with `s ≠ 0`,
`(s⁻¹ * z) • G + (s⁻¹ * Rx) • Q = R`. -/
theorem ecdsa_verify_sound (G : E) (d k z Rx s : ZMod r)
    (hs : s ≠ 0) (hsig : k * s = z + Rx * d) :
    let Q := d • G
    let R := k • G
    (s⁻¹ * z) • G + (s⁻¹ * Rx) • Q = R := by
  intro Q R
  dsimp only [Q, R]
  rw [smul_smul, ← add_smul]
  have hcoeff : s⁻¹ * z + s⁻¹ * Rx * d = k := by
    have hmul : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
    calc
      s⁻¹ * z + s⁻¹ * Rx * d = s⁻¹ * (z + Rx * d) := by ring
      _ = s⁻¹ * (k * s) := by rw [← hsig]
      _ = k * (s⁻¹ * s) := by ring
      _ = k * 1 := by rw [hmul]
      _ = k := mul_one k
  rw [hcoeff]

end PubkeyRecovery

section BIP62LowS

/-- BIP-62 low-`s` canonical half predicate on `ZMod r`: `s.val ≤ r / 2`. -/
def isLowS {r : ℕ} (s : ZMod r) : Prop :=
  s.val ≤ r / 2

/-- BIP-62 canonical low-`s` normalizer on `ZMod r`. -/
def normalizeLowS {r : ℕ} (s : ZMod r) : ZMod r :=
  if s.val ≤ r / 2 then s else -s

/-- **ECDSA malleability and BIP-62 low-`s` uniqueness**:
for any odd prime `r` (`r % 2 = 1`), any nonzero `s : ZMod r`, and any
ECDSA signing relation `k * s = z + Rx * d`:
1. Negating `(k, s) ↦ (-k, -s)` preserves the signing equation `(-k) * (-s) = z + Rx * d`;
2. `s` and `-s` are distinct and sum to `r` in canonical representatives (`s.val + (-s).val = r`);
3. **BIP-62 uniqueness**: exactly one of `s` and `-s` satisfies `isLowS` (`val ≤ r / 2`);
4. `normalizeLowS s` always satisfies `isLowS` and is idempotent (`normalizeLowS (normalizeLowS s) = normalizeLowS s`). -/
theorem ecdsa_malleability_low_s {r : ℕ} [Fact r.Prime] (hr_odd : r % 2 = 1)
    (d k z Rx s : ZMod r) (hs : s ≠ 0) (hsig : k * s = z + Rx * d) :
    (-k) * (-s) = z + Rx * d ∧
    s ≠ -s ∧
    s.val + (-s).val = r ∧
    (isLowS s ↔ ¬ isLowS (-s)) ∧
    isLowS (normalizeLowS s) ∧
    normalizeLowS (normalizeLowS s) = normalizeLowS s := by
  have hr_pos : 0 < r := (Fact.out : r.Prime).pos
  have : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
  have hs_pos : 0 < s.val := by
    by_contra h0
    have hv0 : s.val = 0 := by omega
    exact hs ((ZMod.val_eq_zero s).mp hv0)
  have hs_lt : s.val < r := s.val_lt
  have hneg_val : (-s).val = r - s.val := by
    rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
  have hsum : s.val + (-s).val = r := by omega
  have hne : s ≠ -s := by
    intro heq
    have hveq : s.val = (-s).val := congrArg ZMod.val heq
    omega
  have hmall : (-k) * (-s) = z + Rx * d := by
    calc (-k) * (-s) = k * s := by ring
      _ = z + Rx * d := hsig
  have hiff : isLowS s ↔ ¬ isLowS (-s) := by
    dsimp only [isLowS]
    omega
  have hnorm_low : isLowS (normalizeLowS s) := by
    dsimp only [normalizeLowS, isLowS]
    split_ifs with h
    · exact h
    · omega
  have hnorm_idem : normalizeLowS (normalizeLowS s) = normalizeLowS s := by
    have hlow : (normalizeLowS s).val ≤ r / 2 := hnorm_low
    change (if (normalizeLowS s).val ≤ r / 2 then normalizeLowS s else -(normalizeLowS s)) = normalizeLowS s
    simp only [hlow, ↓reduceIte]
  exact ⟨hmall, hne, hsum, hiff, hnorm_low, hnorm_idem⟩

end BIP62LowS

section NonceReuseExtraction

/-- **ECDSA nonce-reuse extraction over `ℤ`**:
given two signatures sharing nonce `k` (`r ∣ (k * s1 - (z1 + Rx * d))` and
`r ∣ (k * s2 - (z2 + Rx * d))`) and modular inverse `uInv` satisfying
`r ∣ ((s1 - s2) * uInv - 1)`, the reused nonce satisfies
`r ∣ ((z1 - z2) * uInv - k)`. -/
theorem ecdsa_nonce_reuse_extract (r k d Rx z1 z2 s1 s2 uInv : ℤ)
    (hsig1 : r ∣ k * s1 - (z1 + Rx * d))
    (hsig2 : r ∣ k * s2 - (z2 + Rx * d))
    (huInv : r ∣ (s1 - s2) * uInv - 1) :
    r ∣ (z1 - z2) * uInv - k := by
  have hdiff : r ∣ k * (s1 - s2) - (z1 - z2) := by
    have hsub : r ∣ (k * s1 - (z1 + Rx * d)) - (k * s2 - (z2 + Rx * d)) :=
      dvd_sub hsig1 hsig2
    have hid : (k * s1 - (z1 + Rx * d)) - (k * s2 - (z2 + Rx * d)) =
        k * (s1 - s2) - (z1 - z2) := by ring
    rw [hid] at hsub
    exact hsub
  have h1 : r ∣ uInv * (k * (s1 - s2) - (z1 - z2)) := dvd_mul_of_dvd_right hdiff uInv
  have h2 : r ∣ k * ((s1 - s2) * uInv - 1) := dvd_mul_of_dvd_right huInv k
  have h3 : r ∣ k * ((s1 - s2) * uInv - 1) - uInv * (k * (s1 - s2) - (z1 - z2)) :=
    dvd_sub h2 h1
  have hid2 : k * ((s1 - s2) * uInv - 1) - uInv * (k * (s1 - s2) - (z1 - z2)) =
      (z1 - z2) * uInv - k := by ring
  rw [hid2] at h3
  exact h3

/-- **End-to-end ECDSA nonce-reuse private-key recovery over `ℤ`**:
chaining `ecdsa_nonce_reuse_extract` with `r ∣ (Rx * RInv - 1)` recovers the
exact private key `d` modulo `r`:
`r ∣ (RInv * (s1 * ((z1 - z2) * uInv) - z1) - d)`. -/
theorem ecdsa_nonce_reuse_key_recovery (r k d Rx z1 z2 s1 s2 uInv RInv : ℤ)
    (hsig1 : r ∣ k * s1 - (z1 + Rx * d))
    (hsig2 : r ∣ k * s2 - (z2 + Rx * d))
    (huInv : r ∣ (s1 - s2) * uInv - 1)
    (hRInv : r ∣ Rx * RInv - 1) :
    r ∣ RInv * (s1 * ((z1 - z2) * uInv) - z1) - d := by
  have hk : r ∣ (z1 - z2) * uInv - k :=
    ecdsa_nonce_reuse_extract r k d Rx z1 z2 s1 s2 uInv hsig1 hsig2 huInv
  have hRd : r ∣ s1 * ((z1 - z2) * uInv) - z1 - Rx * d := by
    have hA : r ∣ s1 * ((z1 - z2) * uInv - k) := dvd_mul_of_dvd_right hk s1
    have hsum : r ∣ s1 * ((z1 - z2) * uInv - k) + (k * s1 - (z1 + Rx * d)) :=
      dvd_add hA hsig1
    have hid : s1 * ((z1 - z2) * uInv - k) + (k * s1 - (z1 + Rx * d)) =
        s1 * ((z1 - z2) * uInv) - z1 - Rx * d := by ring
    rw [hid] at hsum
    exact hsum
  have hB : r ∣ RInv * (s1 * ((z1 - z2) * uInv) - z1 - Rx * d) :=
    dvd_mul_of_dvd_right hRd RInv
  have hC : r ∣ d * (Rx * RInv - 1) := dvd_mul_of_dvd_right hRInv d
  have htot : r ∣ RInv * (s1 * ((z1 - z2) * uInv) - z1 - Rx * d) + d * (Rx * RInv - 1) :=
    dvd_add hB hC
  have hid2 : RInv * (s1 * ((z1 - z2) * uInv) - z1 - Rx * d) + d * (Rx * RInv - 1) =
      RInv * (s1 * ((z1 - z2) * uInv) - z1) - d := by ring
  rw [hid2] at htot
  exact htot

/-- **Field-level `ZMod r` nonce-reuse key recovery**:
when `s1 ≠ s2` and `Rx ≠ 0` in `ZMod r`, `d = Rx⁻¹ * (s1 * ((z1 - z2) * (s1 - s2)⁻¹) - z1)`. -/
theorem ecdsa_nonce_reuse_key_recovery_zmod {r : ℕ} [Fact r.Prime]
    (k d Rx z1 z2 s1 s2 : ZMod r)
    (hsig1 : k * s1 = z1 + Rx * d)
    (hsig2 : k * s2 = z2 + Rx * d)
    (hsdiff : s1 ≠ s2) (hRx : Rx ≠ 0) :
    k = (z1 - z2) * (s1 - s2)⁻¹ ∧
    d = Rx⁻¹ * (s1 * ((z1 - z2) * (s1 - s2)⁻¹) - z1) := by
  have hsub_ne : s1 - s2 ≠ 0 := sub_ne_zero.mpr hsdiff
  have hk_eq : k = (z1 - z2) * (s1 - s2)⁻¹ := by
    have hdiff : k * (s1 - s2) = z1 - z2 := by linear_combination hsig1 - hsig2
    calc
      k = k * 1 := (mul_one k).symm
      _ = k * ((s1 - s2) * (s1 - s2)⁻¹) := by rw [mul_inv_cancel₀ hsub_ne]
      _ = (k * (s1 - s2)) * (s1 - s2)⁻¹ := by ring
      _ = (z1 - z2) * (s1 - s2)⁻¹ := by rw [hdiff]
  have hd_eq : d = Rx⁻¹ * (s1 * ((z1 - z2) * (s1 - s2)⁻¹) - z1) := by
    rw [← hk_eq]
    have hmul : Rx⁻¹ * Rx = 1 := inv_mul_cancel₀ hRx
    calc
      d = 1 * d := (one_mul d).symm
      _ = (Rx⁻¹ * Rx) * d := by rw [hmul]
      _ = Rx⁻¹ * ((z1 + Rx * d) - z1) := by ring
      _ = Rx⁻¹ * (k * s1 - z1) := by rw [← hsig1]
      _ = Rx⁻¹ * (s1 * k - z1) := by ring
  exact ⟨hk_eq, hd_eq⟩

/-- Concrete check that secp256k1's prime subgroup order `r` is odd (`r % 2 = 1`),
so BIP-62 low-`s` uniqueness applies directly to secp256k1. -/
theorem secp256k1_order_odd :
    115792089237316195423570985008687907852837564279074904382605163141518161494337 % 2 = 1 := by
  norm_num

end NonceReuseExtraction

end J0EcdsaEcrecover
