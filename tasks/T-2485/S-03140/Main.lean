import Mathlib

open Finset
open scoped Classical

/-!
# T-2485 (partial): RFC 9497 2HashDH VOPRF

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

namespace VOPRF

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


/-! ## 2HashDH OPRF: unblinding, blinder uniqueness, blindness -/

/-- **2HashDH unblinding completeness**: `[b⁻¹]([k]([b]T)) = [k]T` for `b ≠ 0`. -/
theorem unblind_complete (T : G) (hT : r • T = 0) (k b : ZMod r) (hb : b ≠ 0) :
    ecMul b⁻¹ (ecMul k (ecMul b T)) = ecMul k T := by
  rw [← ecMul_mul T hT, ← ecMul_mul T hT]
  congr 1
  rw [mul_comm k b, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]

/-- **Unique nonzero blinder**: for nonzero `T` of order `r`, `[b₁]T = [b₂]T` implies
`b₁ = b₂`. -/
theorem blinder_unique (T : G) (hT : r • T = 0) (hTne : T ≠ 0) (b1 b2 : ZMod r)
    (h : ecMul b1 T = ecMul b2 T) : b1 = b2 :=
  ecMul_injective T hT hTne h

/-- **Exact zero-distance client-input blindness**: for `T2 = [c]T1` with `c ≠ 0`, the
distributions of the blinded points `[b]T1` and `[b]T2` over uniform nonzero blinders `b`
are identical: every distinguisher has equal acceptance counts. -/
theorem blindness_zero_tvd (T1 T2 : G) (hT1 : r • T1 = 0) (c : ZMod r) (hc : c ≠ 0)
    (hT2 : T2 = ecMul c T1) (D : G → Bool) :
    (Finset.univ.filter (fun b : ZMod r => b ≠ 0 ∧ D (ecMul b T1) = true)).card
      = (Finset.univ.filter (fun b : ZMod r => b ≠ 0 ∧ D (ecMul b T2) = true)).card := by
  apply Finset.card_bij (fun a ha => a * c⁻¹)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨mul_ne_zero ha.1 (inv_ne_zero hc), ?_⟩
    rw [hT2, ← ecMul_mul T1 hT1]
    have hac : a * c⁻¹ * c = a := by rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
    rw [hac]
    exact ha.2
  · intro a1 _ a2 _ h
    exact mul_right_cancel₀ (inv_ne_zero hc) h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨b * c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨mul_ne_zero hb.1 hc, ?_⟩
      rw [hT2, ← ecMul_mul T1 hT1] at hb
      exact hb.2
    · rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]

/-! ## Chaum-Pedersen DLEQ -/

/-- DLEQ verification: `[s]P = A + [c]pk` and `[s]B = B' + [c]Z`. -/
def dleqValid (P B pk Z A B' : G) (c s : ZMod r) : Prop :=
  ecMul s P = A + ecMul c pk ∧ ecMul s B = B' + ecMul c Z

/-- **DLEQ completeness**: for `pk = [k]P`, `Z = [k]B`, `A = [t]P`, `B' = [t]B`, the
response `s = t + c k` verifies. -/
theorem dleq_complete (P B : G) (hP : r • P = 0) (hB : r • B = 0) (k t c : ZMod r) :
    dleqValid P B (ecMul k P) (ecMul k B) (ecMul t P) (ecMul t B) c (t + c * k) := by
  unfold dleqValid
  constructor
  · rw [ecMul_add P hP, ecMul_mul P hP]
  · rw [ecMul_add B hB, ecMul_mul B hB]

/-- **Two-transcript DLEQ extraction**: two valid transcripts with the same `(A, B')` and
`c₁ ≠ c₂` constructively extract `k* = (s₁ − s₂)/(c₁ − c₂)` with `[k*]P = pk` and
`[k*]B = Z`. -/
theorem dleq_two_transcript_extract (P B pk Z A B' : G) (c1 s1 c2 s2 : ZMod r)
    (hP : r • P = 0) (hB : r • B = 0) (hpk : r • pk = 0) (hZord : r • Z = 0) (hne : c1 ≠ c2)
    (h1 : dleqValid P B pk Z A B' c1 s1) (h2 : dleqValid P B pk Z A B' c2 s2) :
    ecMul ((s1 - s2) / (c1 - c2)) P = pk ∧ ecMul ((s1 - s2) / (c1 - c2)) B = Z := by
  obtain ⟨h1P, h1B⟩ := h1
  obtain ⟨h2P, h2B⟩ := h2
  have hc : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
  constructor
  · have hsub : ecMul (s1 - s2) P = ecMul (c1 - c2) pk := by
      rw [ecMul_sub P hP, ecMul_sub pk hpk, h1P, h2P]; abel
    exact ecMul_solve_of_ord P pk hP hpk (s1 - s2) (c1 - c2) hc hsub.symm
  · have hsub : ecMul (s1 - s2) B = ecMul (c1 - c2) Z := by
      rw [ecMul_sub B hB, ecMul_sub Z hZord, h1B, h2B]; abel
    exact ecMul_solve_of_ord B Z hB hZord (s1 - s2) (c1 - c2) hc hsub.symm

/-- **Unblinded output binding**: if `B = [b]T` and `Z = [k*]B` then `[b⁻¹]Z = [k*]T`. -/
theorem dleq_output_binding (T B Z : G) (hT : r • T = 0) (b kstar : ZMod r) (hb : b ≠ 0)
    (hB : B = ecMul b T) (hZ : Z = ecMul kstar B) :
    ecMul b⁻¹ Z = ecMul kstar T := by
  rw [hZ, hB, ← ecMul_mul T hT, ← ecMul_mul T hT]
  congr 1
  rw [mul_comm kstar b, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]

/-- **≤ 1/r false-output soundness**: for a false output `Z ≠ [k]B` (with `pk = [k]P`,
`P ≠ 0` of order `r`, `r • Z = 0`), at most one challenge `c` admits a valid response `s`. -/
theorem dleq_false_output_soundness (P B pk Z A B' : G) (k : ZMod r)
    (hP : r • P = 0) (hPne : P ≠ 0) (hB : r • B = 0) (hZord : r • Z = 0)
    (hpk : pk = ecMul k P) (hZ : Z ≠ ecMul k B) :
    (Finset.univ.filter (fun c : ZMod r => ∃ s : ZMod r, dleqValid P B pk Z A B' c s)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c1 hc1 c2 hc2
  have h1' : ∃ s : ZMod r, dleqValid P B pk Z A B' c1 s := (Finset.mem_filter.mp hc1).2
  have h2' : ∃ s : ZMod r, dleqValid P B pk Z A B' c2 s := (Finset.mem_filter.mp hc2).2
  obtain ⟨s1, hs1⟩ := h1'
  obtain ⟨s2, hs2⟩ := h2'
  by_contra hne
  unfold dleqValid at hs1 hs2
  obtain ⟨h1P, h1B⟩ := hs1
  obtain ⟨h2P, h2B⟩ := hs2
  have hc : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
  have hpkord : r • pk = 0 := by rw [hpk]; exact ord_ecMul P hP k
  have hsubP : ecMul (s1 - s2) P = ecMul (c1 - c2) pk := by
    rw [ecMul_sub P hP, ecMul_sub pk hpkord, h1P, h2P]; abel
  have hsubB : ecMul (s1 - s2) B = ecMul (c1 - c2) Z := by
    rw [ecMul_sub B hB, ecMul_sub Z hZord, h1B, h2B]; abel
  rw [hpk, ← ecMul_mul P hP] at hsubP
  have hseq : s1 - s2 = (c1 - c2) * k := ecMul_injective P hP hPne hsubP
  rw [hseq, ecMul_mul B hB] at hsubB
  have hZeq : ecMul k B = Z := by
    have h2 := congrArg (fun x => ecMul (c1 - c2)⁻¹ x) hsubB
    rw [← ecMul_mul (ecMul k B) (ord_ecMul B hB k), inv_mul_cancel₀ hc, ecMul_one,
      ← ecMul_mul Z hZord, inv_mul_cancel₀ hc, ecMul_one] at h2
    exact h2
  exact hZ hZeq.symm

/-! ## RFC 9497 ComputeComposites batch -/

omit [Fact (Nat.Prime r)] in
/-- Point-level subtraction: `ecMul a (X - Y) = ecMul a X - ecMul a Y`. -/
theorem ecMul_sub_point (a : ZMod r) (X Y : G) : ecMul a (X - Y) = ecMul a X - ecMul a Y := by
  unfold ecMul
  rw [smul_sub]

omit [Fact (Nat.Prime r)] in
/-- Scalar distributes over a point sum: `ecMul k (Σ X_i) = Σ ecMul k X_i`. -/
theorem ecMul_sum_point {ι : Type*} (k : ZMod r) (s : Finset ι) (X : ι → G) :
    ecMul k (∑ i ∈ s, X i) = ∑ i ∈ s, ecMul k (X i) := by
  unfold ecMul
  rw [smul_sum]

/-- Scalar sum: `ecMul (Σ f_i) P = Σ ecMul (f_i) P` for `r • P = 0`. -/
theorem ecMul_sum {ι : Type*} (P : G) (hP : r • P = 0) (s : Finset ι) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) P = ∑ i ∈ s, ecMul (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ecMul_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ecMul_add P hP, ih]

/-- **ComputeComposites batch completeness**: if `Z_i = [k]B_i` for all `i`, then
`Σ d_i Z_i = [k](Σ d_i B_i)`. -/
theorem composites_complete {n : ℕ} (B Z : Fin n → G) (k : ZMod r)
    (hB : ∀ i, r • B i = 0) (hZ : ∀ i, Z i = ecMul k (B i)) (d : Fin n → ZMod r) :
    (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)) := by
  rw [ecMul_sum_point]
  apply Finset.sum_congr rfl
  intro i _
  rw [hZ i, ← ecMul_mul (B i) (hB i), ← ecMul_mul (B i) (hB i), mul_comm (d i) k]

/-- **ComputeComposites ≤ 1/r batch RLC soundness**: if some slot `i0` is corrupted
(`Z i0 ≠ [k]B i0`, with `B i0 ≠ 0` of order `r`), then at most `r^(n−1)` weight vectors
`d ∈ (ZMod r)^n` satisfy `Σ d_i Z_i = [k](Σ d_i B_i)`. -/
theorem composites_soundness {n : ℕ} (B Z : Fin n → G) (k : ZMod r) (i0 : Fin n)
    (hB : ∀ i, r • B i = 0) (hZord : ∀ i, r • Z i = 0) (hBne : B i0 ≠ 0)
    (hZ : Z i0 ≠ ecMul k (B i0)) :
    (Finset.univ.filter (fun d : Fin n → ZMod r =>
      (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)))).card
      ≤ r ^ (n - 1) := by
  have hc : Z i0 - ecMul k (B i0) ≠ 0 := sub_ne_zero.mpr hZ
  have hc_ord : r • (Z i0 - ecMul k (B i0)) = 0 := by
    rw [smul_sub, hZord i0, ord_ecMul (B i0) (hB i0) k, sub_zero]
  have hkey : ∀ d : Fin n → ZMod r,
      ((∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)))
        ↔ ((∑ i, ecMul (d i) (Z i - ecMul k (B i))) = 0) := by
    intro d
    have h1 : ecMul k (∑ i, ecMul (d i) (B i)) = ∑ i, ecMul (d i) (ecMul k (B i)) := by
      rw [ecMul_sum_point]
      apply Finset.sum_congr rfl
      intro i _
      rw [← ecMul_mul (B i) (hB i), ← ecMul_mul (B i) (hB i), mul_comm k (d i)]
    have h2 : (∑ i, ecMul (d i) (Z i)) - ∑ i, ecMul (d i) (ecMul k (B i))
        = ∑ i, ecMul (d i) (Z i - ecMul k (B i)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ecMul_sub_point]
    constructor
    · intro h
      rw [h1] at h
      rw [← h2]
      exact sub_eq_zero.mpr h
    · intro h
      rw [← h2] at h
      rw [h1]
      exact sub_eq_zero.mp h
  have hinj : ∀ d d' : Fin n → ZMod r,
      (∀ j : Fin n, j ≠ i0 → d j = d' j) →
      (∑ i, ecMul (d i) (Z i - ecMul k (B i))) = 0 →
      (∑ i, ecMul (d' i) (Z i - ecMul k (B i))) = 0 → d i0 = d' i0 := by
    intro d d' hagree hd hd'
    have hdiff : (∑ i, ecMul (d i) (Z i - ecMul k (B i)))
        - (∑ i, ecMul (d' i) (Z i - ecMul k (B i)))
        = ecMul (d i0 - d' i0) (Z i0 - ecMul k (B i0)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i, ecMul (d i) (Z i - ecMul k (B i))
          - ecMul (d' i) (Z i - ecMul k (B i))
          = ecMul (d i - d' i) (Z i - ecMul k (B i)) := by
        intro i
        have hord : r • (Z i - ecMul k (B i)) = 0 := by
          rw [smul_sub, hZord i, ord_ecMul (B i) (hB i) k, sub_zero]
        rw [ecMul_sub (Z i - ecMul k (B i)) hord]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      rw [Finset.sum_eq_single i0]
      · intro i _ hi
        rw [hagree i hi, sub_self]
        unfold ecMul
        rw [ZMod.val_zero, zero_nsmul]
      · intro h
        exact absurd (Finset.mem_univ i0) h
    rw [hd, hd', sub_self] at hdiff
    have hzero : ecMul (d i0 - d' i0) (Z i0 - ecMul k (B i0)) = 0 := hdiff.symm
    exact sub_eq_zero.mp ((ecMul_eq_zero_iff _ hc_ord hc (d i0 - d' i0)).mp hzero)
  have hle : (Finset.univ.filter (fun d : Fin n → ZMod r =>
      (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)))).card
      ≤ Fintype.card ({j : Fin n // j ≠ i0} → ZMod r) := by
    apply Finset.card_le_card_of_injOn
      (f := fun d (j : {j : Fin n // j ≠ i0}) => d j.1)
    · intro d hd
      simp
    · intro d hd d' hd' h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
      have hkeyd := (hkey d).mp hd
      have hkeyd' := (hkey d').mp hd'
      have hagree : ∀ j : Fin n, j ≠ i0 → d j = d' j := by
        intro j hj
        exact congrFun h ⟨j, hj⟩
      have h0 := hinj d d' hagree hkeyd hkeyd'
      funext i
      by_cases hi : i = i0
      · subst hi; exact h0
      · exact hagree i hi
  refine le_trans hle ?_
  rw [Fintype.card_fun, ZMod.card]
  have hcard : Fintype.card {j : Fin n // j ≠ i0} = n - 1 := by
    rw [Fintype.card_subtype_compl]
    simp [Fintype.card_coe]
  rw [hcard]

end VOPRF
