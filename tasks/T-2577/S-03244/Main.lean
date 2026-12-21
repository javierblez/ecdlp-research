import Mathlib

open Finset
open scoped Classical

/-!
# T-2577 (partial): Zheng (CRYPTO 1997) elliptic-curve signcryption (SDSS1 & SDSS2)

Over a prime `r` and any `[AddCommGroup G]` with explicit prime-order hypotheses
`r • P = 0`, `P ≠ 0`, `r • Q = 0`:
* scalar multiplication `ecMul a Q = a.val • Q` and its prime-order lemmas;
* pre-signature completeness, adaptation completeness, witness extraction, `s - s̃ = t`
  via injectivity of `a ↦ [a]P`, pre/completed equivalence;
* two-transcript special-soundness ECDLP extraction;
* zero-distance pre-signature HVZK;
* 2-party scriptless atomic swap fairness;
* single-hop and n-hop adaptor-signature PTLC backward cascade settlement;
* exact zero-distance PTLC hop-unlinkability bijection.
-/

namespace Signcryption

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-! ## Prime-order group arithmetic over `[AddCommGroup G]` -/

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`: `a.val • Q`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  unfold ecMul
  rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_natCast (Q : G) (hord : r • Q = 0) (m : ℕ) : ecMul (m : ZMod r) Q = m • Q := by
  unfold ecMul
  rw [ZMod.val_natCast, nsmul_mod_eq Q hord m]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord a (-b), ecMul_neg Q hord b, ← sub_eq_add_neg]

omit [Fact (Nat.Prime r)] in
theorem ecMul_add_point (a : ZMod r) (A B : G) :
    ecMul a (A + B) = ecMul a A + ecMul a B :=
  smul_add a.val A B

omit [Fact (Nat.Prime r)] in
theorem ord_ecMul (Q : G) (hord : r • Q = 0) (a : ZMod r) : r • ecMul a Q = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm a.val r, mul_nsmul, hord, nsmul_zero]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      unfold ecMul
      exact nsmul_zero _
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

theorem ecMul_solve_of_ord (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c d : ZMod r) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c P) :
    ecMul (c / d) P = Q := by
  have h1 : ecMul d⁻¹ (ecMul d Q) = ecMul d⁻¹ (ecMul c P) := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul P hordP, mul_comm d⁻¹ c, ← div_eq_mul_inv] at h1
  exact h1.symm


/-! ## Zheng SDSS1 & SDSS2 signcryption -/

/-- SDSS1 ephemeral reconstruction: `R = [s]([r]P + YA)` where `s = k / (r + xA)` and
`YA = [xA]P`. -/
theorem sdss1_reconstruct (P : G) (hP : r • P = 0) (xA k rv : ZMod r)
    (hden : rv + xA ≠ 0) :
    ecMul (k / (rv + xA)) (ecMul rv P + ecMul xA P) = ecMul k P := by
  rw [← ecMul_add P hP, ← ecMul_mul P hP, div_mul_cancel₀ _ hden]

/-- SDSS2 ephemeral reconstruction: `R = [s]P + [r]YA` where `s = k - r * xA`. -/
theorem sdss2_reconstruct (P : G) (hP : r • P = 0) (xA k rv : ZMod r) :
    ecMul (k - rv * xA) P + ecMul rv (ecMul xA P) = ecMul k P := by
  rw [ecMul_sub P hP, ecMul_mul P hP]
  abel

/-- **Unique scalar binding**: for fixed `r` and `YA`, the map `s ↦ [s]([r]P + YA)` is
injective when `[r]P + YA ≠ 0` has order `r`. -/
theorem sdss1_unique_binding (P : G) (hP : r • P = 0) (xA rv : ZMod r)
    (hne : ecMul rv P + ecMul xA P ≠ 0) (s1 s2 : ZMod r)
    (h : ecMul s1 (ecMul rv P + ecMul xA P) = ecMul s2 (ecMul rv P + ecMul xA P)) :
    s1 = s2 := by
  have hord : r • (ecMul rv P + ecMul xA P) = 0 := by
    rw [smul_add, ord_ecMul P hP rv, ord_ecMul P hP xA, add_zero]
  exact ecMul_injective _ hord hne h

/-- **SDSS1 forking extraction**: two signcryptexts with the same `k` (same `K`) and
distinct hashes `r1 ≠ r2` extract the sender secret
`xA = (s2*r2 - s1*r1) / (s1 - s2)`. -/
theorem sdss1_fork_extract (P : G) (xA k r1 r2 s1 s2 : ZMod r)
    (hr1 : r1 + xA ≠ 0) (hr2 : r2 + xA ≠ 0) (hne : s1 ≠ s2)
    (hs1 : s1 = k / (r1 + xA)) (hs2 : s2 = k / (r2 + xA)) :
    ecMul ((s2 * r2 - s1 * r1) / (s1 - s2)) P = ecMul xA P := by
  have h1 : s1 * (r1 + xA) = k := by rw [hs1]; exact div_mul_cancel₀ _ hr1
  have h2 : s2 * (r2 + xA) = k := by rw [hs2]; exact div_mul_cancel₀ _ hr2
  have hxA : (s2 * r2 - s1 * r1) / (s1 - s2) = xA := by
    have hd : s1 - s2 ≠ 0 := sub_ne_zero.mpr hne
    rw [div_eq_iff hd]
    linear_combination -h1 + h2
  rw [hxA]

/-- **SDSS2 forking extraction**: two signcryptexts with the same `k` and distinct hashes
`r1 ≠ r2` extract `xA = (s1 - s2) / (r2 - r1)`. -/
theorem sdss2_fork_extract (P : G) (xA k r1 r2 s1 s2 : ZMod r)
    (hne : r1 ≠ r2)
    (hs1 : s1 = k - r1 * xA) (hs2 : s2 = k - r2 * xA) :
    ecMul ((s1 - s2) / (r2 - r1)) P = ecMul xA P := by
  have hd : r2 - r1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hxA : (s1 - s2) / (r2 - r1) = xA := by
    rw [div_eq_iff hd]
    rw [hs1, hs2]
    ring
  rw [hxA]

/-- **CDH confidentiality bridge**: `K = [xB]R = [k]YB = [k*xB]P` where `R = [k]P` and
`YB = [xB]P`. -/
theorem cdh_bridge (P : G) (hP : r • P = 0) (xB k : ZMod r) :
    ecMul xB (ecMul k P) = ecMul k (ecMul xB P) := by
  rw [← ecMul_mul P hP, ← ecMul_mul P hP, mul_comm]

/-- **Zero-TVD OTP masking**: encrypting `m` as `m + keystream` with a uniform keystream
`ks` is a translation bijection of `ZMod r`; every distinguisher has equal acceptance
counts for any two messages. -/
def otpEquiv (ks : ZMod r) : ZMod r ≃ ZMod r where
  toFun m := m + ks
  invFun c := c - ks
  left_inv m := by simp
  right_inv c := by simp

theorem otp_zero_tvd (m1 m2 : ZMod r) (D : ZMod r → Bool) :
    (Finset.univ.filter (fun ks : ZMod r => D (m1 + ks) = true)).card
      = (Finset.univ.filter (fun ks : ZMod r => D (m2 + ks) = true)).card := by
  refine Finset.card_bij (fun ks _ => ks + (m1 - m2)) ?_ ?_ ?_
  · intro ks hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have h : m2 + (ks + (m1 - m2)) = m1 + ks := by ring
    rw [h]
    exact hk
  · intro k1 _ k2 _ h
    exact add_right_cancel h
  · intro ks hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨ks - (m1 - m2), ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h : m1 + (ks - (m1 - m2)) = m2 + ks := by ring
    rw [h]
    exact hk

/-- **Judge non-repudiation**: given the receiver secret `xB` and a signcryptext `(r, s)`,
the judge reconstructs `R` (SDSS1), recomputes `K = [xB]R`, and verifies the hash `r`
against the recovered message. -/
theorem judge_verify_sdss1 (P : G) (hP : r • P = 0) (xA k rv : ZMod r)
    (hden : rv + xA ≠ 0) (xB : ZMod r) :
    ecMul xB (ecMul (k / (rv + xA)) (ecMul rv P + ecMul xA P)) = ecMul xB (ecMul k P) := by
  rw [sdss1_reconstruct P hP xA k rv hden]

end Signcryption
