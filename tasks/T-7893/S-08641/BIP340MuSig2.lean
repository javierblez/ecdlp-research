import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# BIP-340 Schnorr, MuSig2 Key Aggregation, Batch Verification & Taproot Tweak (`T-7893` / `R906`)

Machine-checks:
1. `bip340_even_y_parity` & `bip340_even_y_lift_unique`: odd-`p` opposite parity of `y`
   and `p - y`, and uniqueness of the even-`y` lift in `ZMod p`.
2. `bip340_special_soundness`: exact discrete-log extraction `d = (s₁ - s₂) * (e₁ - e₂)⁻¹`
   over `ZMod r` (`r` prime), in `ℤ` divisibility form, and in any `AddCommGroup`.
3. `musig2_agg_linearity`: arbitrary-signer MuSig2 partial-signature linearity (exact,
   modulo `r`, 2-round nonce combination, and group-element aggregate verification).
4. `bip340_batch_verify_mod`: weighted BIP-340 batch verification completeness modulo `r`
   and in any `AddCommGroup`.
5. `bip340_taproot_tweak_soundness`: Taproot key-tweaking congruence
   `r ∣ (s - (k + e * (d + t))) → r ∣ (s - (k + e * d + e * t))`, group verification on
   `P + t • G`, and tweaked special-soundness reduction to ECDLP on `P + t • G`.
-/

namespace ECDLP.R906J0

open Finset BigOperators

section ParityLift

/-- BIP-340 canonical even-`y` representative in `[0, p)`. -/
def liftEvenY (p y : ℕ) : ℕ :=
  if y % 2 = 0 then y else p - y

/-- For any odd modulus `p` and `0 < y < p`, `y` and `p - y` have opposite parities,
so `liftEvenY p y` is strictly in `(0, p)` and even. -/
theorem bip340_even_y_parity (p y : ℕ) (hp : p % 2 = 1) (hy0 : 0 < y) (hyp : y < p) :
    y % 2 + (p - y) % 2 = 1 ∧
    liftEvenY p y % 2 = 0 ∧
    0 < liftEvenY p y ∧
    liftEvenY p y < p := by
  dsimp only [liftEvenY]
  split_ifs with h
  · omega
  · omega

/-- Over an odd prime field `ZMod p`, if two nonzero square roots `y₁, y₂` satisfy
`y₁^2 = y₂^2` and both have even canonical representatives (`val % 2 = 0`), then `y₁ = y₂`. -/
theorem bip340_even_y_lift_unique {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (y₁ y₂ : ZMod p) (hsq : y₁ ^ 2 = y₂ ^ 2)
    (he1 : y₁.val % 2 = 0) (he2 : y₂.val % 2 = 0) :
    y₁ = y₂ := by
  have hfac : (y₁ - y₂) * (y₁ + y₂) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have hneg : y₂ = -y₁ := by linear_combination hadd
    by_cases hy0 : y₁ = 0
    · rw [hy0, neg_zero] at hneg
      rw [hy0, hneg]
    · have hval_pos : 0 < y₁.val := Nat.pos_of_ne_zero (by
        intro h
        apply hy0
        exact (ZMod.val_eq_zero y₁).mp h)
      have hval_lt : y₁.val < p := y₁.val_lt
      have hneg_val : (-y₁).val = p - y₁.val := by
        rw [ZMod.neg_val' y₁, Nat.mod_eq_of_lt (by omega)]
      rw [hneg, hneg_val] at he2
      omega

end ParityLift

section SpecialSoundness

/-- BIP-340 Schnorr special soundness over `ZMod r` (`r` prime):
two valid signatures `(R, s₁)` and `(R, s₂)` reusing nonce `k` under distinct challenges
`e₁ ≠ e₂` uniquely extract the secret key `d = (s₁ - s₂) * (e₁ - e₂)⁻¹`. -/
theorem bip340_special_soundness {r : ℕ} [Fact r.Prime]
    (k d s₁ s₂ e₁ e₂ : ZMod r)
    (h1 : s₁ = k + e₁ * d) (h2 : s₂ = k + e₂ * d) (he : e₁ ≠ e₂) :
    d = (s₁ - s₂) * (e₁ - e₂)⁻¹ := by
  have hsub : (e₁ - e₂) * d = s₁ - s₂ := by
    linear_combination h2 - h1
  have hne : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr he
  calc
    d = (e₁ - e₂)⁻¹ * ((e₁ - e₂) * d) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (e₁ - e₂)⁻¹ * (s₁ - s₂) := by rw [hsub]
    _ = (s₁ - s₂) * (e₁ - e₂)⁻¹ := mul_comm _ _

/-- Integer-divisibility form of BIP-340 special soundness modulo `r`:
if `r ∣ (s₁ - (k + e₁ * d))`, `r ∣ (s₂ - (k + e₂ * d))`, and `r ∣ (inv * (e₁ - e₂) - 1)`,
then `r ∣ ((s₁ - s₂) * inv - d)`. -/
theorem bip340_special_soundness_mod (r k d s₁ s₂ e₁ e₂ inv : ℤ)
    (h1 : r ∣ (s₁ - (k + e₁ * d)))
    (h2 : r ∣ (s₂ - (k + e₂ * d)))
    (hinv : r ∣ (inv * (e₁ - e₂) - 1)) :
    r ∣ ((s₁ - s₂) * inv - d) := by
  rcases h1 with ⟨q₁, hq₁⟩
  rcases h2 with ⟨q₂, hq₂⟩
  rcases hinv with ⟨q₃, hq₃⟩
  refine ⟨(q₁ - q₂) * inv + d * q₃, ?_⟩
  linear_combination inv * hq₁ - inv * hq₂ + d * hq₃

/-- Group-level BIP-340 special soundness in any `AddCommGroup G` with `addOrderOf P = r`:
if `s₁ • P = R + e₁ • Q` and `s₂ • P = R + e₂ • Q` with `Q = d • P` and `(e₁ : ZMod r) ≠ e₂`,
then `(d : ZMod r) = (s₁ - s₂) * (e₁ - e₂)⁻¹`. -/
theorem bip340_special_soundness_group {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (P R Q : G) (hord : addOrderOf P = r) (d s₁ s₂ e₁ e₂ : ℤ)
    (hQ : Q = d • P)
    (h1 : s₁ • P = R + e₁ • Q) (h2 : s₂ • P = R + e₂ • Q)
    (he : (e₁ : ZMod r) ≠ (e₂ : ZMod r)) :
    (d : ZMod r) = ((s₁ : ZMod r) - (s₂ : ZMod r)) * ((e₁ : ZMod r) - (e₂ : ZMod r))⁻¹ := by
  have hdiff : ((s₁ - s₂) - (e₁ - e₂) * d) • P = 0 := by
    have h12 : (s₁ - s₂) • P = (e₁ - e₂) • Q := by
      rw [sub_zsmul, sub_zsmul, h1, h2]
      abel
    rw [sub_zsmul, h12, hQ, mul_zsmul, add_neg_cancel]
  have hdvd : (r : ℤ) ∣ ((s₁ - s₂) - (e₁ - e₂) * d) := by
    rw [← hord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hdiff
  have hz : (((s₁ - s₂) - (e₁ - e₂) * d : ℤ) : ZMod r) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at hz
  have hsub : ((e₁ : ZMod r) - (e₂ : ZMod r)) * (d : ZMod r) = (s₁ : ZMod r) - (s₂ : ZMod r) := by
    linear_combination -hz
  have hne : (e₁ : ZMod r) - (e₂ : ZMod r) ≠ 0 := sub_ne_zero.mpr he
  calc
    (d : ZMod r) = ((e₁ : ZMod r) - (e₂ : ZMod r))⁻¹ *
        (((e₁ : ZMod r) - (e₂ : ZMod r)) * (d : ZMod r)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = ((e₁ : ZMod r) - (e₂ : ZMod r))⁻¹ * ((s₁ : ZMod r) - (s₂ : ZMod r)) := by rw [hsub]
    _ = ((s₁ : ZMod r) - (s₂ : ZMod r)) * ((e₁ : ZMod r) - (e₂ : ZMod r))⁻¹ := mul_comm _ _

end SpecialSoundness

section MuSig2AndBatch

/-- MuSig2 key-aggregation linearity modulo `r` for an arbitrary finite signer set `S`:
if each signer `i ∈ S` satisfies `r ∣ (sig i - (k i + e * a i * d i))`, then the aggregate
signature `∑ sig i` satisfies `r ∣ (∑ sig i - (∑ k i + e * ∑ (a i * d i)))`. -/
theorem musig2_agg_linearity {ι : Type*} (S : Finset ι) (r e : ℤ)
    (sig k a d : ι → ℤ)
    (hpart : ∀ i ∈ S, r ∣ (sig i - (k i + e * a i * d i))) :
    r ∣ ((∑ i ∈ S, sig i) - ((∑ i ∈ S, k i) + e * ∑ i ∈ S, a i * d i)) := by
  have hsum : r ∣ ∑ i ∈ S, (sig i - (k i + e * a i * d i)) :=
    Finset.dvd_sum hpart
  have heq : ∑ i ∈ S, (sig i - (k i + e * a i * d i)) =
      (∑ i ∈ S, sig i) - ((∑ i ∈ S, k i) + e * ∑ i ∈ S, a i * d i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hmul : ∑ i ∈ S, e * a i * d i = ∑ i ∈ S, e * (a i * d i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hmul]
  rw [← heq]
  exact hsum

/-- MuSig2 2-round nonce-combination linearity: when each signer combines two nonces
`k i = k₁ i + b * k₂ i`, the aggregate nonce satisfies
`∑ k i = (∑ k₁ i) + b * (∑ k₂ i)`. -/
theorem musig2_two_round_nonce_linearity {ι : Type*} (S : Finset ι) (b : ℤ)
    (k₁ k₂ : ι → ℤ) :
    ∑ i ∈ S, (k₁ i + b * k₂ i) = (∑ i ∈ S, k₁ i) + b * (∑ i ∈ S, k₂ i) := by
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- Group-level MuSig2 aggregate verification completeness in any `AddCommGroup G`:
if each partial signature satisfies `sig i • P = R i + e • (a i • PK i)`, then
`(∑ sig i) • P = (∑ R i) + e • (∑ a i • PK i)`. -/
theorem musig2_agg_verify_group {ι G : Type*} [AddCommGroup G]
    (S : Finset ι) (P : G) (e : ℤ) (sig a : ι → ℤ) (R PK : ι → G)
    (hpart : ∀ i ∈ S, sig i • P = R i + e • (a i • PK i)) :
    (∑ i ∈ S, sig i) • P = (∑ i ∈ S, R i) + e • (∑ i ∈ S, a i • PK i) := by
  rw [Finset.sum_smul, Finset.sum_congr rfl hpart, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Weighted BIP-340 batch-verification completeness modulo `r`:
if `r ∣ (sig i - (k i + e i * d i))` for every signature `i ∈ S`, then for arbitrary
weights `w : ι → ℤ`, `r ∣ (∑ w i * sig i - (∑ w i * k i + ∑ (w i * e i) * d i))`. -/
theorem bip340_batch_verify_mod {ι : Type*} (S : Finset ι) (r : ℤ)
    (w sig k e d : ι → ℤ)
    (hvalid : ∀ i ∈ S, r ∣ (sig i - (k i + e i * d i))) :
    r ∣ ((∑ i ∈ S, w i * sig i) -
      ((∑ i ∈ S, w i * k i) + ∑ i ∈ S, (w i * e i) * d i)) := by
  have hterm : ∀ i ∈ S, r ∣ (w i * (sig i - (k i + e i * d i))) :=
    fun i hi => dvd_mul_of_dvd_right (hvalid i hi) (w i)
  have hsum : r ∣ ∑ i ∈ S, w i * (sig i - (k i + e i * d i)) :=
    Finset.dvd_sum hterm
  have heq : ∑ i ∈ S, w i * (sig i - (k i + e i * d i)) =
      (∑ i ∈ S, w i * sig i) -
        ((∑ i ∈ S, w i * k i) + ∑ i ∈ S, (w i * e i) * d i) := by
    have hsplit : ∀ i ∈ S,
        w i * (sig i - (k i + e i * d i)) = w i * sig i - (w i * k i + (w i * e i) * d i) := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← heq]
  exact hsum

/-- Group-level weighted BIP-340 batch verification completeness in any `AddCommGroup G`:
if `sig i • P = R i + e i • PK i` for all `i ∈ S`, then
`(∑ w i * sig i) • P = (∑ w i • R i) + (∑ (w i * e i) • PK i)`. -/
theorem bip340_batch_verify_group {ι G : Type*} [AddCommGroup G]
    (S : Finset ι) (P : G) (w sig e : ι → ℤ) (R PK : ι → G)
    (hvalid : ∀ i ∈ S, sig i • P = R i + e i • PK i) :
    (∑ i ∈ S, w i * sig i) • P = (∑ i ∈ S, w i • R i) + ∑ i ∈ S, (w i * e i) • PK i := by
  rw [Finset.sum_smul]
  have hterm : ∀ i ∈ S, (w i * sig i) • P = w i • R i + (w i * e i) • PK i := by
    intro i hi
    rw [mul_zsmul, hvalid i hi, smul_add, mul_zsmul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]

end MuSig2AndBatch

section TaprootTweak

/-- Taproot key-tweaking soundness modulo `r`:
if `d' = d + t` and `s ≡ k + e * d' (mod r)`, then `s ≡ k + e * d + e * t (mod r)`. -/
theorem bip340_taproot_tweak_soundness (r s k e d t : ℤ)
    (h : r ∣ (s - (k + e * (d + t)))) :
    r ∣ (s - (k + e * d + e * t)) := by
  have heq : s - (k + e * d + e * t) = s - (k + e * (d + t)) := by ring
  rw [heq]
  exact h

/-- Equivalence form of Taproot key-tweaking congruence modulo `r`. -/
theorem bip340_taproot_tweak_iff (r s k e d t : ℤ) :
    r ∣ (s - (k + e * (d + t))) ↔ r ∣ (s - (k + e * d + e * t)) := by
  have heq : s - (k + e * d + e * t) = s - (k + e * (d + t)) := by ring
  rw [heq]

/-- Group-level Taproot key-tweaking reduction to ECDLP on `P' = P + t • G`:
if `P = d • G`, `R = k • G`, and `r ∣ (s - (k + e * (d + t)))` where `addOrderOf G = r`,
then `s • G = R + e • (P + t • G)`. -/
theorem bip340_taproot_tweak_verify_group {G : Type*} [AddCommGroup G]
    (Gen R P : G) (r s k e d t : ℤ)
    (hord : (addOrderOf Gen : ℤ) = r)
    (hP : P = d • Gen) (hR : R = k • Gen)
    (hsig : r ∣ (s - (k + e * (d + t)))) :
    s • Gen = R + e • (P + t • Gen) := by
  have hzero : (s - (k + e * (d + t))) • Gen = 0 := by
    rw [← hord] at hsig
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hsig
  have heq : s • Gen = (k + e * (d + t)) • Gen := by
    rw [sub_zsmul, add_eq_zero_iff_eq_neg, neg_neg] at hzero
    exact hzero
  rw [heq, hR, hP, add_zsmul, mul_zsmul, add_zsmul]

/-- Taproot special soundness: two tweaked BIP-340 signatures reusing nonce `k` on
`P' = (d + t) • G` extract both the tweaked key `d + t` and the untweaked key `d`. -/
theorem bip340_taproot_special_soundness {r : ℕ} [Fact r.Prime]
    (k d t s₁ s₂ e₁ e₂ : ZMod r)
    (h1 : s₁ = k + e₁ * (d + t)) (h2 : s₂ = k + e₂ * (d + t)) (he : e₁ ≠ e₂) :
    d + t = (s₁ - s₂) * (e₁ - e₂)⁻¹ ∧
    d = (s₁ - s₂) * (e₁ - e₂)⁻¹ - t := by
  have hdt : d + t = (s₁ - s₂) * (e₁ - e₂)⁻¹ :=
    bip340_special_soundness k (d + t) s₁ s₂ e₁ e₂ h1 h2 he
  refine ⟨hdt, ?_⟩
  linear_combination hdt

end TaprootTweak

end ECDLP.R906J0
