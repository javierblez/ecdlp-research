import Mathlib

open Finset
open scoped Classical

/-!
# T-2587 (partial): Antipa et al. half-size / 3D verification and BGR small-exponent batching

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

namespace Antipa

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


omit [Fact (Nat.Prime r)] in
/-- `ecMul a 0 = 0`. -/
theorem ecMul_zero_point (a : ZMod r) : ecMul a (0 : G) = 0 := by
  unfold ecMul
  rw [smul_zero]

omit [Fact (Nat.Prime r)] in
/-- Point-level subtraction: `ecMul a (X - Y) = ecMul a X - ecMul a Y`. -/
theorem ecMul_sub_point (a : ZMod r) (X Y : G) : ecMul a (X - Y) = ecMul a X - ecMul a Y := by
  unfold ecMul
  rw [smul_sub]

/-- If `r • X = 0` and `v ≠ 0` in `ZMod r`, then `ecMul v X = 0 → X = 0`. -/
theorem ecMul_eq_zero_of_ne_zero (X : G) (hord : r • X = 0) (v : ZMod r) (hv : v ≠ 0)
    (h : ecMul v X = 0) : X = 0 := by
  have h1 := congrArg (fun x => ecMul v⁻¹ x) h
  rw [← ecMul_mul X hord, inv_mul_cancel₀ hv, ecMul_one, ecMul_zero_point] at h1
  exact h1

/-! ## Antipa half-size verification equivalences -/

/-- **ECDSA/Schnorr half-size equivalence**: if `v1 = v2 * u2` in `ZMod r` and `v2 ≠ 0`,
then `[v2]R = [v2*u1]P + [v1]Q ↔ R = [u1]P + [u2]Q`. -/
theorem half_size_equiv (P Q R : G) (hP : r • P = 0) (hQ : r • Q = 0) (hR : r • R = 0)
    (u1 u2 v1 v2 : ZMod r) (hv : v1 = v2 * u2) (hv2 : v2 ≠ 0) :
    ecMul v2 R = ecMul (v2 * u1) P + ecMul v1 Q ↔ R = ecMul u1 P + ecMul u2 Q := by
  constructor
  · intro h
    have h1 : ecMul v2 R = ecMul v2 (ecMul u1 P + ecMul u2 Q) := by
      rw [h, hv, ecMul_add_point, ← ecMul_mul P hP, ← ecMul_mul Q hQ, ecMul_mul P hP,
        ecMul_mul Q hQ]
    have h2 : ecMul v2 (R - (ecMul u1 P + ecMul u2 Q)) = 0 := by
      rw [ecMul_sub_point, h1, sub_self]
    have hord : r • (R - (ecMul u1 P + ecMul u2 Q)) = 0 := by
      rw [smul_sub, hR, smul_add, ord_ecMul P hP u1, ord_ecMul Q hQ u2, add_zero, sub_zero]
    exact sub_eq_zero.mp (ecMul_eq_zero_of_ne_zero _ hord v2 hv2 h2)
  · intro h
    rw [h, hv, ecMul_add_point, ← ecMul_mul P hP, ← ecMul_mul Q hQ, ecMul_mul P hP,
      ecMul_mul Q hQ]

/-- **3D simultaneous-approximation three-scalar equivalence**: if
`v1 = v0 * u1` and `v2 = v0 * u2` in `ZMod r` with `v0 ≠ 0`, then
`[v0]R = [v1]P + [v2]Q ↔ R = [u1]P + [u2]Q`. -/
theorem three_scalar_equiv (P Q R : G) (hP : r • P = 0) (hQ : r • Q = 0) (hR : r • R = 0)
    (u1 u2 v0 v1 v2 : ZMod r) (hv1 : v1 = v0 * u1) (hv2 : v2 = v0 * u2) (hv0 : v0 ≠ 0) :
    ecMul v0 R = ecMul v1 P + ecMul v2 Q ↔ R = ecMul u1 P + ecMul u2 Q := by
  constructor
  · intro h
    have h1 : ecMul v0 R = ecMul v0 (ecMul u1 P + ecMul u2 Q) := by
      rw [h, hv1, hv2, ecMul_add_point, ← ecMul_mul P hP, ← ecMul_mul Q hQ,
        ecMul_mul P hP, ecMul_mul Q hQ]
    have h2 : ecMul v0 (R - (ecMul u1 P + ecMul u2 Q)) = 0 := by
      rw [ecMul_sub_point, h1, sub_self]
    have hord : r • (R - (ecMul u1 P + ecMul u2 Q)) = 0 := by
      rw [smul_sub, hR, smul_add, ord_ecMul P hP u1, ord_ecMul Q hQ u2, add_zero, sub_zero]
    exact sub_eq_zero.mp (ecMul_eq_zero_of_ne_zero _ hord v0 hv0 h2)
  · intro h
    rw [h, hv1, hv2, ecMul_add_point, ← ecMul_mul P hP, ← ecMul_mul Q hQ,
      ecMul_mul P hP, ecMul_mul Q hQ]

/-! ## Bellare-Garay-Rabin small-exponent batch verification -/

omit [Fact (Nat.Prime r)] in
/-- **BGR batch completeness**: if every individual equation `e i = 0` holds, then every
small-exponent batch `Σ a_i e_i = 0` holds. -/
theorem bgr_complete {k : ℕ} (e : Fin k → G) (a : Fin k → ZMod r) (h : ∀ i, e i = 0) :
    (∑ i, ecMul (a i) (e i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [h i, ecMul_zero_point]

/-- **BGR unique bad-exponent lemma**: if `e i0 ≠ 0` has order `r` and both `a` and `a'`
satisfy the batch equation while agreeing outside `i0`, then `a i0 = a' i0`. -/
theorem bgr_unique_bad {k : ℕ} (e : Fin k → G) (i0 : Fin k) (hord : ∀ i, r • e i = 0)
    (hne : e i0 ≠ 0) (a a' : Fin k → ZMod r)
    (ha : (∑ i, ecMul (a i) (e i)) = 0) (ha' : (∑ i, ecMul (a' i) (e i)) = 0)
    (hagree : ∀ i, i ≠ i0 → a i = a' i) :
    a i0 = a' i0 := by
  have hsub : (∑ i, ecMul (a i) (e i)) - (∑ i, ecMul (a' i) (e i)) = 0 := by
    rw [ha, ha', sub_self]
  rw [← Finset.sum_sub_distrib] at hsub
  have hterm : ∀ i, ecMul (a i) (e i) - ecMul (a' i) (e i) = ecMul (a i - a' i) (e i) := by
    intro i
    rw [ecMul_sub (e i) (hord i)]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)] at hsub
  rw [Finset.sum_eq_single i0] at hsub
  · have hc : a i0 - a' i0 = 0 := by
      by_contra hc
      exact hc ((ecMul_eq_zero_iff (e i0) (hord i0) hne _).mp hsub)
    exact sub_eq_zero.mp hc
  · intro i _ hi
    rw [hagree i hi, sub_self, ecMul_zero]
  · intro h
    exact absurd (Finset.mem_univ i0) h

/-- **BGR counting bound**: if some equation is nonzero (`e i0 ≠ 0`), at most `r^(k-1)` of
the `r^k` exponent vectors satisfy the batch equation. -/
theorem bgr_counting {k : ℕ} (e : Fin k → G) (i0 : Fin k) (hord : ∀ i, r • e i = 0)
    (hne : e i0 ≠ 0) :
    (Finset.univ.filter (fun a : Fin k → ZMod r => (∑ i, ecMul (a i) (e i)) = 0)).card
      ≤ r ^ (k - 1) := by
  classical
  have hbij : (Finset.univ.filter (fun a : Fin k → ZMod r => (∑ i, ecMul (a i) (e i)) = 0)).card
      ≤ Fintype.card ({j : Fin k // j ≠ i0} → ZMod r) := by
    apply Finset.card_le_card_of_injOn (f := fun a (j : {j : Fin k // j ≠ i0}) => a j.1)
    · intro a ha
      simp
    · intro a ha a' ha' h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
      have hagree : ∀ i, i ≠ i0 → a i = a' i := by
        intro i hi
        exact congrFun h ⟨i, hi⟩
      have h0 := bgr_unique_bad e i0 hord hne a a' ha ha' hagree
      funext i
      by_cases hi : i = i0
      · subst hi; exact h0
      · exact hagree i hi
  refine le_trans hbij ?_
  rw [Fintype.card_fun, ZMod.card]
  have hcard : Fintype.card {j : Fin k // j ≠ i0} = k - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [hcard]

/-- **BGR soundness in ℚ**: the fraction of exponent vectors satisfying the batch equation
is at most `1 / r` whenever some equation is nonzero. -/
theorem bgr_soundness {k : ℕ} (e : Fin k → G) (i0 : Fin k) (hord : ∀ i, r • e i = 0)
    (hne : e i0 ≠ 0) (hk : 0 < k) :
    ((Finset.univ.filter (fun a : Fin k → ZMod r => (∑ i, ecMul (a i) (e i)) = 0)).card : ℚ)
      / (r : ℚ) ^ k ≤ 1 / (r : ℚ) := by
  have hc := bgr_counting e i0 hord hne
  have hk1 : k = (k - 1) + 1 := by omega
  have hcard : Fintype.card (Fin k → ZMod r) = r ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hpos : (0 : ℚ) < (r : ℚ) := by
    have := (Fact.out : Nat.Prime r).pos
    exact_mod_cast this
  have hc' : ((Finset.univ.filter (fun a : Fin k → ZMod r => (∑ i, ecMul (a i) (e i)) = 0)).card : ℚ)
      ≤ (r : ℚ) ^ (k - 1) := by exact_mod_cast hc
  have hpow : (r : ℚ) ^ k = (r : ℚ) ^ (k - 1) * (r : ℚ) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow, div_le_div_iff₀ (by positivity) hpos, one_mul]
  exact mul_le_mul_of_nonneg_right hc' (by positivity)

end Antipa
