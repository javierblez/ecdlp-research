import Mathlib

/-!
# Generic structural-precondition witnesses for prime-field ECDLP checklists

This standalone Lean 4 + Mathlib file provides proof-carrying witnesses for the
structural preconditions collected by a generic ECDLP checklist:

* anomalous order (`#E = p`, trace `1`);
* trace-zero order (`#E = p + 1`, trace `0`) and its odd-prime divisor
  arithmetic (`p ≡ -1`);
* small embedding degree (`p^k ≡ 1 mod r` for a supplied bound);
* smooth group order (prime-factor list with largest-prime bound);
* scalar automorphism witness with Burnside orbit counts and the
  negation-invariant observation barrier;
* rational torsion witness with order/divisibility soundness;
* twist-order arithmetic from the Frobenius trace;
* Frobenius-eigenvalue witness for a small prime `ℓ`.

Every structure carries witnesses and proofs; these are structural flags and
arithmetic consequences, not attack proofs or security assertions.
-/

namespace ECDLPStructuralChecklist

/-! ## 1. Order/trace arithmetic witnesses -/

/-- The Frobenius trace determined by the prime field size and group order. -/
def FrobeniusTrace (p order : ℕ) : ℤ := (p : ℤ) + 1 - (order : ℤ)

/-- Positive structural witness for anomalous group order `order = p`. -/
structure AnomalousOrderWitness (p order : ℕ) where
  p_prime : Nat.Prime p
  order_eq : order = p

namespace AnomalousOrderWitness

variable {p order : ℕ}

/-- The anomalous condition forces Frobenius trace `1`. -/
theorem trace_eq_one (C : AnomalousOrderWitness p order) :
    FrobeniusTrace p order = 1 := by
  unfold FrobeniusTrace
  rw [C.order_eq]
  ring

/-- The anomalous order is positive. -/
theorem order_pos (C : AnomalousOrderWitness p order) : 0 < order := by
  rw [C.order_eq]
  exact C.p_prime.pos

/-- The anomalous order exceeds `1`. -/
theorem order_gt_one (C : AnomalousOrderWitness p order) : 1 < order := by
  rw [C.order_eq]
  exact C.p_prime.one_lt

end AnomalousOrderWitness

/-- Positive structural witness for trace-zero order `order = p + 1`. -/
structure TraceZeroOrderWitness (p order : ℕ) where
  p_prime : Nat.Prime p
  order_eq : order = p + 1

namespace TraceZeroOrderWitness

variable {p order : ℕ}

/-- Trace-zero status forces Frobenius trace `0`. -/
theorem trace_eq_zero (C : TraceZeroOrderWitness p order) :
    FrobeniusTrace p order = 0 := by
  unfold FrobeniusTrace
  rw [C.order_eq, Nat.cast_add, Nat.cast_one]
  ring

/-- The trace-zero order is positive. -/
theorem order_pos (C : TraceZeroOrderWitness p order) : 0 < order := by
  rw [C.order_eq]
  exact Nat.succ_pos p

/-- The trace-zero order strictly exceeds `p`. -/
theorem order_gt_p (C : TraceZeroOrderWitness p order) : p < order := by
  rw [C.order_eq]
  omega

/-- If an odd prime `r` divides a trace-zero order, then `p ≡ -1 (mod r)`. -/
theorem mod_eq_neg_one_of_prime_dvd (C : TraceZeroOrderWitness p order) {r : ℕ}
    (_hr : Nat.Prime r) (hdvd : r ∣ order) : (p : ZMod r) = -1 := by
  have hp1 : ((p + 1 : ℕ) : ZMod r) = 0 := by
    rw [← C.order_eq]
    exact (ZMod.natCast_eq_zero_iff order r).mpr hdvd
  have hp_add : (p : ZMod r) + 1 = 0 := by
    simpa using hp1
  exact eq_neg_of_add_eq_zero_left hp_add

/-- The odd prime divisor consequence gives `p² ≡ 1 (mod r)`. -/
theorem pow_two_eq_one_of_prime_dvd (C : TraceZeroOrderWitness p order) {r : ℕ}
    (hr : Nat.Prime r) (hdvd : r ∣ order) : (p : ZMod r) ^ 2 = 1 := by
  rw [C.mod_eq_neg_one_of_prime_dvd hr hdvd]
  ring

end TraceZeroOrderWitness

/-! ## 2. Small embedding-degree witness -/

/-- Existence of a positive exponent `k ≤ K` with `p^k ≡ 1 (mod r)`. -/
def HasSmallEmbedding (p r K : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ (p : ZMod r) ^ k = 1

/-- Proof-carrying small embedding-degree witness. -/
structure SmallEmbeddingWitness (p r K : ℕ) where
  r_prime : Nat.Prime r
  exponent : ℕ
  exponent_pos : 0 < exponent
  exponent_le : exponent ≤ K
  pow_eq_one : (p : ZMod r) ^ exponent = 1

namespace SmallEmbeddingWitness

variable {p r K : ℕ}

/-- Soundness: the supplied exponent witnesses a small embedding degree. -/
theorem sound (C : SmallEmbeddingWitness p r K) : HasSmallEmbedding p r K :=
  ⟨C.exponent, C.exponent_pos, C.exponent_le, C.pow_eq_one⟩

/-- The actual multiplicative order of `p` in `ZMod r` is at most `K`. -/
theorem orderOf_le (C : SmallEmbeddingWitness p r K) :
    orderOf (p : ZMod r) ≤ K := by
  have hdvd : orderOf (p : ZMod r) ∣ C.exponent :=
    orderOf_dvd_of_pow_eq_one C.pow_eq_one
  have hpos : 0 < orderOf (p : ZMod r) :=
    Nat.pos_of_dvd_of_pos hdvd C.exponent_pos
  exact (Nat.le_of_dvd C.exponent_pos hdvd).trans C.exponent_le

/-- The witness exponent gives the divisibility `r ∣ p^exponent - 1`. -/
theorem dvd_pow_sub_one (C : SmallEmbeddingWitness p r K) (hp : 1 ≤ p) :
    r ∣ p ^ C.exponent - 1 := by
  have hcast : ((p ^ C.exponent : ℕ) : ZMod r) =
      ((1 : ℕ) : ZMod r) := by
    simpa using C.pow_eq_one
  have hmod : p ^ C.exponent ≡ 1 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff (p ^ C.exponent) 1 r).mp hcast
  exact (Nat.modEq_iff_dvd'
    (Nat.one_le_pow C.exponent p hp)).mp hmod.symm

end SmallEmbeddingWitness

/-! ## 3. Smooth-order (Pohlig-Hellman precondition) witness -/

/-- `N` is `B`-smooth: every prime divisor of `N` is at most `B`. -/
def IsSmoothOrder (N B : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ N → q ≤ B

private theorem prime_dvd_list_prod_mem {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, (∀ a ∈ l, a.Prime) → q ∣ l.prod → q ∈ l
  | [], _, h => by
      simp only [List.prod_nil] at h
      exact False.elim (hq.ne_one (Nat.dvd_one.mp h))
  | a :: t, hprime, h => by
      rw [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with ha | ht
      · have hap : a.Prime := hprime a (by simp)
        have hqa : q = a := (Nat.prime_dvd_prime_iff_eq hq hap).mp ha
        simp [hqa]
      · exact List.mem_cons_of_mem _
          (prime_dvd_list_prod_mem hq
            (fun x hx => hprime x (by simp [hx])) ht)

private theorem list_prod_le_pow_length {B : ℕ} (l : List ℕ)
    (h : ∀ q ∈ l, q ≤ B) : l.prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.prod_cons, List.length_cons, pow_succ]
      have ha : a ≤ B := h a (by simp)
      have ht : t.prod ≤ B ^ t.length :=
        ih (fun q hq => h q (by simp [hq]))
      calc
        a * t.prod ≤ B * B ^ t.length := Nat.mul_le_mul ha ht
        _ = B ^ t.length * B := by rw [mul_comm]

/-- Proof-carrying factorization witness certifying that `N` is `B`-smooth. -/
structure SmoothOrderWitness (N B : ℕ) where
  factors : List ℕ
  factors_prime : ∀ q ∈ factors, q.Prime
  product_eq : factors.prod = N
  factors_le : ∀ q ∈ factors, q ≤ B

namespace SmoothOrderWitness

variable {N B : ℕ}

/-- Soundness: `N` is `B`-smooth. -/
theorem sound (C : SmoothOrderWitness N B) : IsSmoothOrder N B := by
  intro q hq hdvd
  have hdvd' : q ∣ C.factors.prod := by
    rwa [C.product_eq]
  exact C.factors_le q (prime_dvd_list_prod_mem hq C.factors_prime hdvd')

/-- The certified product is positive. -/
theorem pos (C : SmoothOrderWitness N B) : 0 < N := by
  rw [← C.product_eq]
  exact List.prod_pos (fun q hq => (C.factors_prime q hq).pos)

/-- The certified product is nonzero. -/
theorem ne_zero (C : SmoothOrderWitness N B) : N ≠ 0 := C.pos.ne'

/-- A prime divides `N` iff it appears in the certified factor list. -/
theorem prime_dvd_iff_mem (C : SmoothOrderWitness N B) {q : ℕ} (hq : q.Prime) :
    q ∣ N ↔ q ∈ C.factors := by
  constructor
  · intro hdvd
    have hdvd' : q ∣ C.factors.prod := by
      rwa [C.product_eq]
    exact prime_dvd_list_prod_mem hq C.factors_prime hdvd'
  · intro hmem
    have hdvd' : q ∣ C.factors.prod := List.dvd_prod hmem
    rwa [C.product_eq] at hdvd'

/-- The product is bounded by `B` raised to the number of listed factors. -/
theorem le_pow_length (C : SmoothOrderWitness N B) :
    N ≤ B ^ C.factors.length := by
  calc
    N = C.factors.prod := C.product_eq.symm
    _ ≤ B ^ C.factors.length := list_prod_le_pow_length C.factors C.factors_le

end SmoothOrderWitness

/-! ## 4. Scalar automorphism and orbit-count witness -/

/-- The scalar multiplication action of a subgroup of `(ZMod r)ˣ` on `ZMod r`. -/
noncomputable instance subgroupMulActionUnits (r : ℕ) (H : Subgroup (ZMod r)ˣ) :
    MulAction H (ZMod r) where
  smul u x := (((u : H) : (ZMod r)ˣ) : ZMod r) * x
  one_smul x := by
    change (((1 : H) : (ZMod r)ˣ) : ZMod r) * x = x
    rw [Subgroup.coe_one, Units.val_one]
    simp
  mul_smul u v x := by
    change (((u * v : H) : (ZMod r)ˣ) : ZMod r) * x =
      (((u : H) : (ZMod r)ˣ) : ZMod r) *
        ((((v : H) : (ZMod r)ˣ) : ZMod r) * x)
    rw [Subgroup.coe_mul, Units.val_mul, mul_assoc]

/-- Proof-carrying scalar automorphism witness on a prime-order subgroup: a
unit `zeta` of prescribed finite order `degree`. -/
structure ScalarAutomorphismWitness (r degree : ℕ) where
  r_prime : Nat.Prime r
  degree_pos : 0 < degree
  zeta : (ZMod r)ˣ
  zeta_order : orderOf zeta = degree

namespace ScalarAutomorphismWitness

variable {r degree : ℕ}

/-- Burnside orbit count for the cyclic scalar automorphism group generated by
`zeta`: `orbits * degree = r + (degree - 1)`. -/
theorem orbit_count (C : ScalarAutomorphismWitness r degree) :
    Nat.card (Quotient (MulAction.orbitRel
        (Subgroup.zpowers C.zeta) (ZMod r))) * degree =
      r + (degree - 1) := by
  have : Fact r.Prime := ⟨C.r_prime⟩
  have : Fintype (Quotient (MulAction.orbitRel
      (Subgroup.zpowers C.zeta) (ZMod r))) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hdpos : 0 < degree := C.degree_pos
  have hr : 1 ≤ r := C.r_prime.one_lt.le
  have : Fintype (Subgroup.zpowers C.zeta) := Fintype.ofFinite _
  have hcardG : Fintype.card (Subgroup.zpowers C.zeta) = degree := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, C.zeta_order]
  have : ∀ g : Subgroup.zpowers C.zeta,
      Fintype (MulAction.fixedBy (ZMod r) g) := fun _ => Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := Subgroup.zpowers C.zeta) (X := ZMod r)
  rw [hcardG] at hburn
  have hfixed : ∀ g : Subgroup.zpowers C.zeta,
      Fintype.card (MulAction.fixedBy (ZMod r) g) =
        if g = 1 then r else 1 := by
    intro g
    by_cases hg : g = 1
    · subst hg
      rw [ite_eq_left rfl]
      let e : MulAction.fixedBy (ZMod r) (1 : Subgroup.zpowers C.zeta) ≃ ZMod r :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp []⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun x => rfl }
      rw [Fintype.card_congr e]
      exact ZMod.card r
    · rw [ite_eq_right hg]
      have hval_ne :
          (((g : Subgroup.zpowers C.zeta) : (ZMod r)ˣ) : ZMod r) ≠ 1 := by
        intro h
        apply hg
        apply Subtype.ext
        exact Units.ext h
      have hzero : ∀ x : ZMod r,
          x ∈ MulAction.fixedBy (ZMod r) g → x = 0 := by
        intro x hx
        change g • x = x at hx
        change (((g : Subgroup.zpowers C.zeta) : (ZMod r)ˣ) : ZMod r) * x = x at hx
        have hx' :
            ((((g : Subgroup.zpowers C.zeta) : (ZMod r)ˣ) : ZMod r) - 1) * x = 0 := by
          rw [sub_mul, one_mul]
          exact sub_eq_zero.mpr hx
        rcases mul_eq_zero.mp hx' with h | h
        · exact absurd h (sub_ne_zero.mpr hval_ne)
        · exact h
      have : Unique (MulAction.fixedBy (ZMod r) g) :=
        { default := ⟨0, by simp [MulAction.mem_fixedBy]⟩
          uniq := fun x => Subtype.ext (hzero x.1 x.2) }
      exact Fintype.card_unique
  have hsum :
      (∑ g : Subgroup.zpowers C.zeta,
        Fintype.card (MulAction.fixedBy (ZMod r) g)) =
        r + (degree - 1) := by
    calc
      (∑ g : Subgroup.zpowers C.zeta,
          Fintype.card (MulAction.fixedBy (ZMod r) g))
          = ∑ g : Subgroup.zpowers C.zeta,
              (if g = 1 then r else 1) :=
            Finset.sum_congr rfl fun g _ => hfixed g
      _ = ∑ g : Subgroup.zpowers C.zeta,
              (1 + if g = 1 then (r - 1) else 0) := by
            apply Finset.sum_congr rfl
            intro g _
            by_cases hg : g = 1
            · subst hg; simp; omega
            · simp [hg]
      _ = ∑ g : Subgroup.zpowers C.zeta, (1 : ℕ) +
              ∑ g : Subgroup.zpowers C.zeta,
                (if g = 1 then (r - 1) else 0) := by
            rw [Finset.sum_add_distrib]
      _ = Fintype.card (Subgroup.zpowers C.zeta) + (r - 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            congr 1
            rw [Finset.sum_ite_eq']
            simp
      _ = degree + (r - 1) := by rw [hcardG]
      _ = r + (degree - 1) := by omega
  exact hburn.symm.trans hsum

/-- Explicit orbit count for an automorphism of order `2` (negation). -/
theorem card_orbits_order_two (C : ScalarAutomorphismWitness r degree)
    (hd : degree = 2) :
    Nat.card (Quotient (MulAction.orbitRel
        (Subgroup.zpowers C.zeta) (ZMod r))) = (r + 1) / 2 := by
  subst degree
  have h := C.orbit_count
  omega

/-- Explicit orbit count for an automorphism of order `3` (cubic CM). -/
theorem card_orbits_order_three (C : ScalarAutomorphismWitness r degree)
    (hd : degree = 3) :
    Nat.card (Quotient (MulAction.orbitRel
        (Subgroup.zpowers C.zeta) (ZMod r))) = (r + 2) / 3 := by
  subst degree
  have h := C.orbit_count
  omega

/-- Explicit orbit count for an automorphism of order `4` (quartic CM). -/
theorem card_orbits_order_four (C : ScalarAutomorphismWitness r degree)
    (hd : degree = 4) :
    Nat.card (Quotient (MulAction.orbitRel
        (Subgroup.zpowers C.zeta) (ZMod r))) = (r + 3) / 4 := by
  subst degree
  have h := C.orbit_count
  omega

/-- Explicit orbit count for an automorphism of order `6`. -/
theorem card_orbits_order_six (C : ScalarAutomorphismWitness r degree)
    (hd : degree = 6) :
    Nat.card (Quotient (MulAction.orbitRel
        (Subgroup.zpowers C.zeta) (ZMod r))) = (r + 5) / 6 := by
  subst degree
  have h := C.orbit_count
  omega

end ScalarAutomorphismWitness

/-- Negation has order `2` in `(ZMod r)ˣ` for an odd prime `r`. -/
theorem orderOf_neg_one_units (r : ℕ) (hr : Nat.Prime r) (hr2 : r ≠ 2) :
    orderOf (-1 : (ZMod r)ˣ) = 2 := by
  have : Fact r.Prime := ⟨hr⟩
  apply orderOf_eq_prime
  · rw [sq, neg_mul_neg, one_mul]
  · intro h
    have hval : ((-1 : (ZMod r)ˣ) : ZMod r) = -1 := rfl
    have hone : ((1 : (ZMod r)ˣ) : ZMod r) = 1 := rfl
    have hneg : (-1 : ZMod r) = 1 := by rw [← hval, h, hone]
    have h2 : (2 : ZMod r) = 0 := by linear_combination -hneg
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h2)
    have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hp2 : 2 ≤ r := hr.two_le
    exact hr2 (le_antisymm hle hp2)

/-- The standard negation witness for an odd prime-order subgroup. -/
noncomputable def negationWitness (r : ℕ) (hr : Nat.Prime r) (hr2 : r ≠ 2) :
    ScalarAutomorphismWitness r 2 where
  r_prime := hr
  degree_pos := by norm_num
  zeta := -1
  zeta_order := orderOf_neg_one_units r hr hr2

/-- Sign-invariant (for example x-only) observations cannot recover more than
half of the nonzero scalars in a prime-order subgroup: each nonzero negation
pair has the same observation, so a decoder can succeed on at most one member
of each pair. -/
theorem sign_invariant_correct_nonzero_le (r : ℕ) (hr : Nat.Prime r) (hr2 : r ≠ 2)
    {β : Type*} (f : ZMod r → β) (hf : ∀ x, f (-x) = f x) (dec : β → ZMod r) :
    Nat.card {x : ZMod r // x ≠ 0 ∧ dec (f x) = x} ≤ (r - 1) / 2 := by
  have : Fact r.Prime := ⟨hr⟩
  classical
  let S : Finset (ZMod r) :=
    Finset.univ.filter (fun x : ZMod r => x ≠ 0 ∧ dec (f x) = x)
  let T : Finset (ZMod r) := S.image (fun x => -x)
  have hTcard : T.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact neg_injective hxy
  have htwo_ne : (2 : ZMod r) ≠ 0 := by
    intro h2
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h2)
    have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hp2 : 2 ≤ r := hr.two_le
    exact hr2 (le_antisymm hle hp2)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    rcases Finset.mem_image.mp hxT with ⟨y, hy, rfl⟩
    have hnegS := Finset.mem_filter.mp hx
    have hyS := Finset.mem_filter.mp hy
    have hy_eq_neg : y = -y := by
      calc
        y = dec (f y) := hyS.2.2.symm
        _ = dec (f (-y)) := by rw [hf y]
        _ = -y := hnegS.2.2
    have h2y : (2 : ZMod r) * y = 0 := by
      have hsum : y + y = 0 := by
        calc
          y + y = y + (-y) := congrArg (fun z => y + z) hy_eq_neg
          _ = 0 := add_neg_cancel y
      simpa [two_mul] using hsum
    exact hyS.2.1 ((mul_eq_zero.mp h2y).resolve_left htwo_ne)
  have hsub : S ∪ T ⊆ Finset.univ.filter (fun x : ZMod r => x ≠ 0) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rcases hx with hxS | hxT
    · exact (Finset.mem_filter.mp hxS).2.1
    · rcases Finset.mem_image.mp hxT with ⟨y, hy, rfl⟩
      exact neg_ne_zero.mpr (Finset.mem_filter.mp hy).2.1
  have hcard_nonzero :
      (Finset.univ.filter (fun x : ZMod r => x ≠ 0)).card = r - 1 := by
    have hfilter : Finset.univ.filter (fun x : ZMod r => x ≠ 0) =
        Finset.univ.erase 0 := by
      ext x
      simp [Finset.mem_erase]
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hTcard, hcard_nonzero] at hle
  have hSle : S.card ≤ (r - 1) / 2 := by omega
  have hcardS : Nat.card {x : ZMod r // x ≠ 0 ∧ dec (f x) = x} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcardS]
  exact hSle

/-! ## 5. Rational torsion witness -/

/-- Proof-carrying rational-torsion witness: a point of exact order `m > 1`. -/
structure RationalTorsionWitness (G : Type*) [AddCommGroup G] (m : ℕ) where
  point : G
  order_eq : addOrderOf point = m
  order_gt_one : 1 < m

namespace RationalTorsionWitness

variable {G : Type*} [AddCommGroup G] {m : ℕ}

/-- The certified torsion point is nonzero. -/
theorem point_ne_zero (C : RationalTorsionWitness G m) : C.point ≠ 0 := by
  intro hpoint
  have hzero : addOrderOf C.point = 1 := by simp [hpoint]
  have hm1 : m = 1 := by rw [← C.order_eq]; exact hzero
  have hgt : 1 < m := C.order_gt_one
  omega

/-- The certified torsion point is annihilated by `m`. -/
theorem nsmul_point_eq_zero (C : RationalTorsionWitness G m) :
    m • C.point = 0 := by
  have h := addOrderOf_nsmul_eq_zero C.point
  rw [C.order_eq] at h
  exact h

/-- Soundness: the group contains a point of exact order `m`. -/
theorem sound (C : RationalTorsionWitness G m) :
    ∃ P : G, addOrderOf P = m :=
  ⟨C.point, C.order_eq⟩

/-- The torsion order is positive. -/
theorem m_pos (C : RationalTorsionWitness G m) : 0 < m :=
  lt_trans Nat.zero_lt_one C.order_gt_one

/-- In a finite group, the rational torsion order divides the group cardinality. -/
theorem m_dvd_card [Fintype G] (C : RationalTorsionWitness G m) :
    m ∣ Fintype.card G := by
  have hcard : Fintype.card (AddSubgroup.zmultiples C.point) = m := by
    rw [Fintype.card_zmultiples, C.order_eq]
  have hdvd : Nat.card (AddSubgroup.zmultiples C.point) ∣ Nat.card G := by
    simpa [AddSubgroup.card_top] using
      (AddSubgroup.card_dvd_of_le (H := AddSubgroup.zmultiples C.point)
        (K := ⊤) le_top)
  have hdvdF : Fintype.card (AddSubgroup.zmultiples C.point) ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using hdvd
  rw [← hcard]
  exact hdvdF

end RationalTorsionWitness

/-! ## 6. Twist-order and Frobenius-root arithmetic witnesses -/

/-- Main-curve order implied by the prime field size and Frobenius trace. -/
def MainOrderFromTrace (p : ℕ) (trace : ℤ) : ℤ := (p : ℤ) + 1 - trace

/-- Quadratic-twist order implied by the prime field size and trace. -/
def TwistOrderFromTrace (p : ℕ) (trace : ℤ) : ℤ := (p : ℤ) + 1 + trace

/-- Supplied twist-order evidence with an exact trace relation and Hasse trace
bound.  This is an arithmetic record; a full twist curve model is supplied by
the curve-specific profile that instantiates it. -/
structure TwistOrderCertificate (p : ℕ) (trace : ℤ) (twistOrder : ℕ) where
  exact_order : (twistOrder : ℤ) = TwistOrderFromTrace p trace
  twist_order_pos : 0 < twistOrder
  hasse_trace_sq : trace ^ 2 ≤ 4 * (p : ℤ)

namespace TwistOrderCertificate

variable {p : ℕ} {trace : ℤ} {twistOrder : ℕ}

/-- The main and twist orders from the same trace sum to `2(p + 1)`. -/
theorem main_add_twist_eq (C : TwistOrderCertificate p trace twistOrder) :
    MainOrderFromTrace p trace + (twistOrder : ℤ) = 2 * ((p : ℤ) + 1) := by
  rw [C.exact_order]
  unfold MainOrderFromTrace TwistOrderFromTrace
  ring

/-- The twist order satisfies the squared Hasse deviation bound around `p + 1`. -/
theorem twist_order_sq_bound (C : TwistOrderCertificate p trace twistOrder) :
    ((twistOrder : ℤ) - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) := by
  rw [C.exact_order]
  unfold TwistOrderFromTrace
  have hsub : (p : ℤ) + 1 + trace - ((p : ℤ) + 1) = trace := by ring
  rw [hsub]
  exact C.hasse_trace_sq

end TwistOrderCertificate

/-- Existence of a Frobenius-eigenvalue root modulo `ell`: a root of
`X² - trace*X + p` in `ZMod ell`. -/
def HasFrobeniusRoot (p : ℕ) (trace : ℤ) (ell : ℕ) : Prop :=
  ∃ r : ZMod ell, r ^ 2 - (trace : ZMod ell) * r + (p : ZMod ell) = 0

/-- Proof-carrying Frobenius-eigenvalue witness modulo a prime `ell`. -/
structure FrobeniusEigenvalueWitness (p : ℕ) (trace : ℤ) (ell : ℕ) where
  ell_prime : Nat.Prime ell
  root : ZMod ell
  char_poly_root :
    root ^ 2 - (trace : ZMod ell) * root + (p : ZMod ell) = 0

namespace FrobeniusEigenvalueWitness

variable {p : ℕ} {trace : ℤ} {ell : ℕ}

/-- Soundness: the characteristic polynomial has a root modulo `ell`. -/
theorem sound (C : FrobeniusEigenvalueWitness p trace ell) :
    HasFrobeniusRoot p trace ell :=
  ⟨C.root, C.char_poly_root⟩

/-- A root of the characteristic polynomial makes its discriminant a square
modulo `ell`. -/
theorem discriminant_square (C : FrobeniusEigenvalueWitness p trace ell) :
    ∃ s : ZMod ell,
      s ^ 2 = (trace : ZMod ell) ^ 2 - 4 * (p : ZMod ell) := by
  refine ⟨2 * C.root - (trace : ZMod ell), ?_⟩
  linear_combination 4 * C.char_poly_root

end FrobeniusEigenvalueWitness

end ECDLPStructuralChecklist
