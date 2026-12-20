import Mathlib

namespace RFC9497VOPRF

open Finset
open scoped Classical

/-!
# T-2485: RFC 9497 2HashDH VOPRF

Standalone Lean 4 + Mathlib formalization over any `[AddCommGroup G]` and prime `r`:
1. Prime-order scalar arithmetic `ecMul` over `ZMod r`.
2. 2HashDH OPRF unblinding completeness, unique nonzero blinder, and exact zero-TVD
   perfect client-input blindness over `(ZMod r) \ {0}`.
3. RFC 9497 Chaum-Pedersen DLEQ completeness, two-transcript extraction binding
   `[k*]P = pk`, `[k*]B = Z`, and unblinded output `[b⁻¹]Z = [k*]T`, plus `≤ 1/r`
   false-output soundness probability.
4. RFC 9497 `ComputeComposites` batch evaluation completeness, per-fiber uniqueness
   along any corrupted slot `i0`, and exact `≤ 1/r` batch RLC soundness probability.
5. CDH unforgeability (pointwise & exact probability) and zero-loss DDH → VOPRF
   pseudorandomness reduction.
-/

section GroupArith

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  unfold ecMul; rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul; rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul; rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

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
theorem ecMul_add_point (a : ZMod r) (X Y : G) :
    ecMul a (X + Y) = ecMul a X + ecMul a Y :=
  smul_add a.val X Y

omit [Fact (Nat.Prime r)] in
theorem ecMul_sub_point (a : ZMod r) (X Y : G) :
    ecMul a (X - Y) = ecMul a X - ecMul a Y :=
  smul_sub a.val X Y

omit [Fact (Nat.Prime r)] in
theorem ecMul_sum_point {ι : Type*} (a : ZMod r) (s : Finset ι) (X : ι → G) :
    ecMul a (∑ i ∈ s, X i) = ∑ i ∈ s, ecMul a (X i) :=
  smul_sum

omit [Fact (Nat.Prime r)] in
theorem ecMul_order (Q : G) (hord : r • Q = 0) (a : ZMod r) : r • ecMul a Q = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm a.val r, mul_nsmul, hord, nsmul_zero]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      unfold ecMul; exact nsmul_zero _
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha; rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

theorem ecMul_solve (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c d : ZMod r) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c P) :
    ecMul (c / d) P = Q := by
  have h1 := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul P hordP, mul_comm d⁻¹ c, ← div_eq_mul_inv] at h1
  exact h1.symm

end GroupArith

/-! ## Section 2: 2HashDH OPRF Completeness, Unique Blinder, and Perfect Blindness -/

section OPRFBlindness

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **2HashDH OPRF unblinding completeness**: `[b⁻¹]([k]([b]T)) = [k]T` for `b ≠ 0`. -/
theorem oprf_unblind_complete (T : G) (hT : r • T = 0) (k b : ZMod r) (hb : b ≠ 0) :
    ecMul b⁻¹ (ecMul k (ecMul b T)) = ecMul k T := by
  rw [← ecMul_mul T hT, ← ecMul_mul T hT]
  congr 1
  rw [mul_comm k b, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]

/-- **Unique nonzero blinder between any two nonzero subgroup elements**:
for `T1 = [t1]P` and `T2 = [t2]P` with `t1 ≠ 0`, `t2 ≠ 0`, there is a unique
`b : ZMod r` with `b ≠ 0` and `[b]T1 = T2` (namely `b = t2 / t1`). -/
theorem oprf_unique_nonzero_blinder (P : G) (hP : r • P = 0) (hPne : P ≠ 0)
    (t1 t2 : ZMod r) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) :
    ∃! b : ZMod r, b ≠ 0 ∧ ecMul b (ecMul t1 P) = ecMul t2 P := by
  refine ⟨t2 / t1, ⟨div_ne_zero ht2 ht1, ?_⟩, ?_⟩
  · rw [← ecMul_mul P hP, div_mul_cancel₀ t2 ht1]
  · intro b ⟨_, hb⟩
    rw [← ecMul_mul P hP] at hb
    have hmul : b * t1 = t2 := ecMul_injective P hP hPne hb
    exact eq_div_of_mul_eq ht1 hmul

/-- Nonzero blinder bijection `b ↦ b * (t1 / t2)` on `(ZMod r) \ {0}`. -/
def blinderShiftEquiv (t1 t2 : ZMod r) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) :
    {b : ZMod r // b ≠ 0} ≃ {b : ZMod r // b ≠ 0} where
  toFun b := ⟨b.1 * (t1 / t2), mul_ne_zero b.2 (div_ne_zero ht1 ht2)⟩
  invFun b' := ⟨b'.1 * (t2 / t1), mul_ne_zero b'.2 (div_ne_zero ht2 ht1)⟩
  left_inv b := by
    apply Subtype.ext; dsimp only
    field_simp [ht1, ht2]
  right_inv b' := by
    apply Subtype.ext; dsimp only
    field_simp [ht1, ht2]

/-- **Exact zero-TVD perfect client-input blindness**:
over uniform nonzero blinders `b ∈ (ZMod r) \ {0}`, any two nonzero subgroup points
`T1 = [t1]P`, `T2 = [t2]P` (`t1 ≠ 0`, `t2 ≠ 0`) induce identical blinded-point
distributions (`|Pr_1(D) - Pr_2(D)| = 0` in `ℚ`) for every distinguisher `D : G → Bool`. -/
theorem oprf_perfect_blindness_zero_tvd (P : G) (hP : r • P = 0)
    (t1 t2 : ZMod r) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (D : G → Bool) :
    |(((Finset.univ.filter (fun b : {x : ZMod r // x ≠ 0} =>
        D (ecMul b.1 (ecMul t1 P)) = true)).card : ℚ) / ((r - 1 : ℕ) : ℚ)) -
     (((Finset.univ.filter (fun b : {x : ZMod r // x ≠ 0} =>
        D (ecMul b.1 (ecMul t2 P)) = true)).card : ℚ) / ((r - 1 : ℕ) : ℚ))| = 0 := by
  let e := blinderShiftEquiv t1 t2 ht1 ht2
  have hcard :
      (Finset.univ.filter (fun b : {x : ZMod r // x ≠ 0} =>
        D (ecMul b.1 (ecMul t1 P)) = true)).card =
      (Finset.univ.filter (fun b : {x : ZMod r // x ≠ 0} =>
        D (ecMul b.1 (ecMul t2 P)) = true)).card := by
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have heq : ecMul (e b).1 (ecMul t2 P) = ecMul b.1 (ecMul t1 P) := by
        dsimp only [e, blinderShiftEquiv, Equiv.coe_fn_mk]
        rw [← ecMul_mul P hP, ← ecMul_mul P hP]
        congr 1
        field_simp [ht2]
      rw [heq]; exact hb
    · intro a _ b _ hab
      exact e.injective hab
    · intro b' hb'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
      refine ⟨e.symm b', ?_, e.apply_symm_apply b'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : ecMul (e.symm b').1 (ecMul t1 P) = ecMul b'.1 (ecMul t2 P) := by
        dsimp only [e, blinderShiftEquiv, Equiv.coe_fn_symm_mk]
        rw [← ecMul_mul P hP, ← ecMul_mul P hP]
        congr 1
        field_simp [ht1]
      rw [heq]; exact hb'
  rw [hcard, sub_self, abs_zero]

end OPRFBlindness

/-! ## Section 3: RFC 9497 Chaum-Pedersen DLEQ Soundness & Output Binding -/

section DLEQ

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Chaum-Pedersen DLEQ verification predicate. -/
def dleqVerify (P B pk Z A B' : G) (c s : ZMod r) : Prop :=
  ecMul s P = A + ecMul c pk ∧ ecMul s B = B' + ecMul c Z

/-- **DLEQ completeness**: an honest prover with `pk = [k]P`, `Z = [k]B`, `A = [t]P`,
`B' = [t]B`, and response `s = t + c * k` verifies. -/
theorem dleq_completeness (P B : G) (hP : r • P = 0) (hB : r • B = 0) (k t c : ZMod r) :
    dleqVerify P B (ecMul k P) (ecMul k B) (ecMul t P) (ecMul t B) c (t + c * k) := by
  unfold dleqVerify
  constructor
  · rw [ecMul_add P hP, ecMul_mul P hP]
  · rw [ecMul_add B hB, ecMul_mul B hB]

/-- **Two-transcript DLEQ extraction & unblinded output binding**:
two valid transcripts `(c1, s1)` and `(c2, s2)` (`c1 ≠ c2`) for the same `(A, B')`
constructively extract `k* = (s1 - s2)/(c1 - c2)` binding `[k*]P = pk`, `[k*]B = Z`,
and for `B = [b]T` (`b ≠ 0`) binding the unblinded VOPRF output `[b⁻¹]Z = [k*]T`. -/
theorem dleq_two_transcript_extract_and_bind
    (P T B pk Z A B' : G) (b c1 s1 c2 s2 : ZMod r)
    (hP : r • P = 0) (hT : r • T = 0) (hB : B = ecMul b T) (hb : b ≠ 0)
    (hpk : r • pk = 0) (hZord : r • Z = 0) (hne : c1 ≠ c2)
    (h1 : dleqVerify P B pk Z A B' c1 s1)
    (h2 : dleqVerify P B pk Z A B' c2 s2) :
    let kstar := (s1 - s2) / (c1 - c2)
    ecMul kstar P = pk ∧ ecMul kstar B = Z ∧ ecMul b⁻¹ Z = ecMul kstar T := by
  have hBord : r • B = 0 := by rw [hB]; exact ecMul_order T hT b
  have hc : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
  have hPk : ecMul ((s1 - s2) / (c1 - c2)) P = pk := by
    have hsub : ecMul (s1 - s2) P = ecMul (c1 - c2) pk := by
      rw [ecMul_sub P hP, ecMul_sub pk hpk, h1.1, h2.1]; abel
    exact ecMul_solve P pk hP hpk (s1 - s2) (c1 - c2) hc hsub.symm
  have hZk : ecMul ((s1 - s2) / (c1 - c2)) B = Z := by
    have hsub : ecMul (s1 - s2) B = ecMul (c1 - c2) Z := by
      rw [ecMul_sub B hBord, ecMul_sub Z hZord, h1.2, h2.2]; abel
    exact ecMul_solve B Z hBord hZord (s1 - s2) (c1 - c2) hc hsub.symm
  refine ⟨hPk, hZk, ?_⟩
  rw [← hZk, hB, oprf_unblind_complete T hT ((s1 - s2) / (c1 - c2)) b hb]

/-- **DLEQ false-output soundness count `≤ 1`**: for a false output `Z ≠ [k]B`
(`pk = [k]P`), at most one challenge `c : ZMod r` admits a valid response `s`. -/
theorem dleq_false_output_card_le_one (P B pk Z A B' : G) (k : ZMod r)
    (hP : r • P = 0) (hPne : P ≠ 0) (hB : r • B = 0) (hZord : r • Z = 0)
    (hpk : pk = ecMul k P) (hZ : Z ≠ ecMul k B) :
    (Finset.univ.filter (fun c : ZMod r => ∃ s : ZMod r, dleqVerify P B pk Z A B' c s)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro c1 hc1 c2 hc2
  obtain ⟨s1, hs1⟩ := (Finset.mem_filter.mp hc1).2
  obtain ⟨s2, hs2⟩ := (Finset.mem_filter.mp hc2).2
  by_contra hne
  have hc : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
  have hpkord : r • pk = 0 := by rw [hpk]; exact ecMul_order P hP k
  have hsubP : ecMul (s1 - s2) P = ecMul (c1 - c2) pk := by
    rw [ecMul_sub P hP, ecMul_sub pk hpkord, hs1.1, hs2.1]; abel
  have hsubB : ecMul (s1 - s2) B = ecMul (c1 - c2) Z := by
    rw [ecMul_sub B hB, ecMul_sub Z hZord, hs1.2, hs2.2]; abel
  rw [hpk, ← ecMul_mul P hP] at hsubP
  have hseq : s1 - s2 = (c1 - c2) * k := ecMul_injective P hP hPne hsubP
  rw [hseq, ecMul_mul B hB] at hsubB
  have hZeq : ecMul k B = Z := by
    have hinv := congrArg (ecMul (c1 - c2)⁻¹) hsubB
    rw [← ecMul_mul (ecMul k B) (ecMul_order B hB k), inv_mul_cancel₀ hc, ecMul_one,
        ← ecMul_mul Z hZord, inv_mul_cancel₀ hc, ecMul_one] at hinv
    exact hinv
  exact hZ hZeq.symm

/-- **Exact `≤ 1/r` single-evaluation DLEQ false-output soundness probability**. -/
theorem dleq_false_output_soundness_prob (P B pk Z A B' : G) (k : ZMod r)
    (hP : r • P = 0) (hPne : P ≠ 0) (hB : r • B = 0) (hZord : r • Z = 0)
    (hpk : pk = ecMul k P) (hZ : Z ≠ ecMul k B) :
    ((Finset.univ.filter (fun c : ZMod r =>
        ∃ s : ZMod r, dleqVerify P B pk Z A B' c s)).card : ℚ) / (r : ℚ) ≤ 1 / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hcard := dleq_false_output_card_le_one P B pk Z A B' k hP hPne hB hZord hpk hZ
  have hq : ((Finset.univ.filter (fun c : ZMod r =>
      ∃ s : ZMod r, dleqVerify P B pk Z A B' c s)).card : ℚ) ≤ 1 := by exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hq (le_of_lt hrpos)

end DLEQ

/-! ## Section 4: RFC 9497 ComputeComposites Batch RLC Soundness -/

section ComputeComposites

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **ComputeComposites batch completeness**: if `Z i = [k](B i)` for all `i`, then
`∑ [d_i]Z_i = [k](∑ [d_i]B_i)` for every weight vector `d`. -/
theorem composites_completeness {n : ℕ} (B Z : Fin n → G) (k : ZMod r)
    (hB : ∀ i, r • B i = 0) (hZ : ∀ i, Z i = ecMul k (B i)) (d : Fin n → ZMod r) :
    (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)) := by
  rw [ecMul_sum_point]
  apply Finset.sum_congr rfl
  intro i _
  rw [hZ i, ← ecMul_mul (B i) (hB i), ← ecMul_mul (B i) (hB i), mul_comm (d i) k]

/-- **Per-fiber uniqueness along a corrupted slot `i0`**: if `Z i0 ≠ [k](B i0)` and
two weight vectors `d, d'` agree on all `j ≠ i0` and both pass the RLC check, then `d i0 = d' i0`. -/
theorem composites_corrupted_slot_unique {n : ℕ} (B Z : Fin n → G) (k : ZMod r) (i0 : Fin n)
    (hB : ∀ i, r • B i = 0) (hZord : ∀ i, r • Z i = 0) (hZ : Z i0 ≠ ecMul k (B i0))
    (d d' : Fin n → ZMod r)
    (hagree : ∀ j : Fin n, j ≠ i0 → d j = d' j)
    (hd : (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)))
    (hd' : (∑ i, ecMul (d' i) (Z i)) = ecMul k (∑ i, ecMul (d' i) (B i))) :
    d i0 = d' i0 := by
  have hc : Z i0 - ecMul k (B i0) ≠ 0 := sub_ne_zero.mpr hZ
  have hc_ord : r • (Z i0 - ecMul k (B i0)) = 0 := by
    rw [smul_sub, hZord i0, ecMul_order (B i0) (hB i0) k, sub_zero]
  have hrewrite : ∀ v : Fin n → ZMod r,
      (∑ i, ecMul (v i) (Z i)) = ecMul k (∑ i, ecMul (v i) (B i)) →
      (∑ i, ecMul (v i) (Z i - ecMul k (B i))) = 0 := by
    intro v hv
    have h1 : ecMul k (∑ i, ecMul (v i) (B i)) = ∑ i, ecMul (v i) (ecMul k (B i)) := by
      rw [ecMul_sum_point]
      apply Finset.sum_congr rfl
      intro i _
      rw [← ecMul_mul (B i) (hB i), ← ecMul_mul (B i) (hB i), mul_comm k (v i)]
    rw [h1] at hv
    have hsub : (∑ i, ecMul (v i) (Z i)) - ∑ i, ecMul (v i) (ecMul k (B i)) = 0 :=
      sub_eq_zero.mpr hv
    rw [← Finset.sum_sub_distrib] at hsub
    simpa only [ecMul_sub_point] using hsub
  have hz1 := hrewrite d hd
  have hz2 := hrewrite d' hd'
  have hdiff : ecMul (d i0 - d' i0) (Z i0 - ecMul k (B i0)) = 0 := by
    have h0 : (∑ i, ecMul (d i) (Z i - ecMul k (B i))) -
        (∑ i, ecMul (d' i) (Z i - ecMul k (B i))) = 0 := by rw [hz1, hz2, sub_self]
    rw [← Finset.sum_sub_distrib] at h0
    have hterm : ∀ i, ecMul (d i) (Z i - ecMul k (B i)) - ecMul (d' i) (Z i - ecMul k (B i)) =
        ecMul (d i - d' i) (Z i - ecMul k (B i)) := by
      intro i
      have hord : r • (Z i - ecMul k (B i)) = 0 := by
        rw [smul_sub, hZord i, ecMul_order (B i) (hB i) k, sub_zero]
      rw [ecMul_sub _ hord]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)] at h0
    rw [Finset.sum_eq_single i0] at h0
    · exact h0
    · intro i _ hi; rw [hagree i hi, sub_self, ecMul_zero]
    · intro h; exact absurd (Finset.mem_univ i0) h
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff _ hc_ord hc (d i0 - d' i0)).mp hdiff)

/-- **ComputeComposites `≤ r^(n-1)` corrupted-batch acceptance count**. -/
theorem composites_batch_soundness_card {n : ℕ} (B Z : Fin n → G) (k : ZMod r) (i0 : Fin n)
    (hB : ∀ i, r • B i = 0) (hZord : ∀ i, r • Z i = 0) (hZ : Z i0 ≠ ecMul k (B i0)) :
    (Finset.univ.filter (fun d : Fin n → ZMod r =>
      (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)))).card ≤ r ^ (n - 1) := by
  classical
  have hle : (Finset.univ.filter (fun d : Fin n → ZMod r =>
      (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)))).card
      ≤ Fintype.card ({j : Fin n // j ≠ i0} → ZMod r) := by
    apply Finset.card_le_card_of_injOn (f := fun d (j : {j : Fin n // j ≠ i0}) => d j.1)
    · intro _ _; simp
    · intro d hd d' hd' heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
      have hagree : ∀ j : Fin n, j ≠ i0 → d j = d' j := fun j hj => congrFun heq ⟨j, hj⟩
      have h0 := composites_corrupted_slot_unique B Z k i0 hB hZord hZ d d' hagree hd hd'
      funext i
      by_cases hi : i = i0
      · subst hi; exact h0
      · exact hagree i hi
  refine le_trans hle ?_
  rw [Fintype.card_fun, ZMod.card]
  have hcard : Fintype.card {j : Fin n // j ≠ i0} = n - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [hcard]

/-- **Exact `≤ 1/r` ComputeComposites batch RLC soundness probability across all `r^n` weight vectors**. -/
theorem composites_batch_soundness_prob {n : ℕ} (B Z : Fin n → G) (k : ZMod r) (i0 : Fin n)
    (hB : ∀ i, r • B i = 0) (hZord : ∀ i, r • Z i = 0) (hZ : Z i0 ≠ ecMul k (B i0)) :
    ((Finset.univ.filter (fun d : Fin n → ZMod r =>
      (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)))).card : ℚ) / ((r : ℚ) ^ n)
      ≤ 1 / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i0)
  have hcard := composites_batch_soundness_card B Z k i0 hB hZord hZ
  have hq : ((Finset.univ.filter (fun d : Fin n → ZMod r =>
      (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)))).card : ℚ) ≤
      (r : ℚ) ^ (n - 1) := by exact_mod_cast hcard
  have hpow : (r : ℚ) ^ n = (r : ℚ) ^ (n - 1) * (r : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hdiv : ((Finset.univ.filter (fun d : Fin n → ZMod r =>
      (∑ i, ecMul (d i) (Z i)) = ecMul k (∑ i, ecMul (d i) (B i)))).card : ℚ) / ((r : ℚ) ^ n)
      ≤ (r : ℚ) ^ (n - 1) / ((r : ℚ) ^ n) :=
    div_le_div_of_nonneg_right hq (le_of_lt (pow_pos hrpos n))
  refine le_trans hdiv ?_
  rw [hpow, div_mul_eq_div_div, div_self (ne_of_gt (pow_pos hrpos (n - 1)))]

end ComputeComposites

/-! ## Section 5: CDH Unforgeability & Zero-Loss DDH → VOPRF Pseudorandomness Reductions -/

section CDHAndDDH

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Pointwise CDH reduction**: any VOPRF output `Y = [k]T` on `pk = [k]P` and `T = [x]P`
is identically the CDH solution `[k * x]P` for `(P, [k]P, [x]P)`. -/
theorem voprf_cdh_pointwise (P : G) (hP : r • P = 0) (k x : ZMod r) (Y : G)
    (hforge : Y = ecMul k (ecMul x P)) :
    Y = ecMul (k * x) P := by
  rw [hforge, ← ecMul_mul P hP]

/-- **Exact zero-loss CDH unforgeability reduction**:
for any adversary `A : G → G → G` taking `(pk = [k]P, T = [x]P)`, its exact VOPRF
unpredictability/forgery probability over `(k, x) ∈ (ZMod r)^2` equals its exact CDH
solving probability over `(k, x) ∈ (ZMod r)^2`. -/
theorem voprf_cdh_unforgeability (P : G) (hP : r • P = 0) (A : G → G → G) :
    ((Finset.univ.filter (fun kx : ZMod r × ZMod r =>
        A (ecMul kx.1 P) (ecMul kx.2 P) = ecMul kx.1 (ecMul kx.2 P))).card : ℚ) / ((r : ℚ) ^ 2) =
    ((Finset.univ.filter (fun kx : ZMod r × ZMod r =>
        A (ecMul kx.1 P) (ecMul kx.2 P) = ecMul (kx.1 * kx.2) P)).card : ℚ) / ((r : ℚ) ^ 2) := by
  have hset :
      Finset.univ.filter (fun kx : ZMod r × ZMod r =>
        A (ecMul kx.1 P) (ecMul kx.2 P) = ecMul kx.1 (ecMul kx.2 P)) =
      Finset.univ.filter (fun kx : ZMod r × ZMod r =>
        A (ecMul kx.1 P) (ecMul kx.2 P) = ecMul (kx.1 * kx.2) P) := by
    apply Finset.filter_congr
    intro kx _
    rw [← ecMul_mul P hP]
  rw [hset]

/-- Exact real VOPRF evaluation acceptance probability of a distinguisher `D : G × G × G → Bool`
on `(pk = [k]P, T = [x]P, Y = [k]T)` over `(k, x) ∈ (ZMod r)^2`. -/
def voprfRealProb (P : G) (D : G × G × G → Bool) : ℚ :=
  ((Finset.univ.filter (fun kx : ZMod r × ZMod r =>
      D (ecMul kx.1 P, ecMul kx.2 P, ecMul kx.1 (ecMul kx.2 P)) = true)).card : ℚ) / ((r : ℚ) ^ 2)

/-- Exact DDH real-tuple acceptance probability of `D` on `([k]P, [x]P, [k*x]P)` over `(ZMod r)^2`. -/
def ddhRealProb (P : G) (D : G × G × G → Bool) : ℚ :=
  ((Finset.univ.filter (fun kx : ZMod r × ZMod r =>
      D (ecMul kx.1 P, ecMul kx.2 P, ecMul (kx.1 * kx.2) P) = true)).card : ℚ) / ((r : ℚ) ^ 2)

/-- Exact random-tuple acceptance probability of `D` on `([k]P, [x]P, [u]P)` over `(ZMod r)^3`. -/
def ddhRandProb (P : G) (D : G × G × G → Bool) : ℚ :=
  ((Finset.univ.filter (fun kxu : ZMod r × ZMod r × ZMod r =>
      D (ecMul kxu.1 P, ecMul kxu.2.1 P, ecMul kxu.2.2 P) = true)).card : ℚ) / ((r : ℚ) ^ 3)

/-- **Zero-loss DDH → VOPRF pseudorandomness reduction**:
for any distinguisher `D : G × G × G → Bool`, the VOPRF pseudorandomness advantage
`|voprfRealProb P D - ddhRandProb P D|` equals the DDH advantage
`|ddhRealProb P D - ddhRandProb P D|` with exact factor `1` (zero loss). -/
theorem voprf_ddh_pseudorandomness_zero_loss (P : G) (hP : r • P = 0)
    (D : G × G × G → Bool) :
    |voprfRealProb (r := r) P D - ddhRandProb (r := r) P D| =
    |ddhRealProb (r := r) P D - ddhRandProb (r := r) P D| := by
  have hreal : voprfRealProb (r := r) P D = ddhRealProb (r := r) P D := by
    unfold voprfRealProb ddhRealProb
    have hset :
        Finset.univ.filter (fun kx : ZMod r × ZMod r =>
          D (ecMul kx.1 P, ecMul kx.2 P, ecMul kx.1 (ecMul kx.2 P)) = true) =
        Finset.univ.filter (fun kx : ZMod r × ZMod r =>
          D (ecMul kx.1 P, ecMul kx.2 P, ecMul (kx.1 * kx.2) P) = true) := by
      apply Finset.filter_congr
      intro kx _
      rw [← ecMul_mul P hP]
    rw [hset]
  rw [hreal]

end CDHAndDDH

end RFC9497VOPRF
