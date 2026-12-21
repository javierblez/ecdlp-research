import Mathlib

/-!
# Generic prime-field ECDLP checklist core: contexts and certificates

This standalone file provides a curve-agnostic, proof-carrying interface layer for
prime-field ECDLP checklist / report-card assembly.

It defines:

* `ShortWeierstrassCurve p` — nonsingular short-Weierstrass parameters over `F_p`;
* `PrimeOrderSubgroupCertificate G r` — a nonzero base point annihilated by a
  prime `r`, with soundness proving exact order, a cyclic-subgroup equivalence
  `ZMod r ≃+ zmultiples base`, and injectivity of scalar multiplication;
* `FactorizationCertificate n` and `CofactorDecompositionCertificate N r c` —
  prime-factor product certificates and exact cofactor decompositions, with
  prime-divisor and divisibility soundness;
* `GroupOrderCertificate G r c` — a finite-group order bundle tying the
  factorization and cofactor witness to `Fintype.card G`;
* `EmbeddingDegreeCertificate p r` — an exact minimal embedding-degree
  certificate `k = ord_r(p)` with power/order equivalence, divisibility of
  `p^k - 1`, and small-embedding-degree equivalence;
* `PrimeFieldECDLPContext G p r` — a generic prime-field curve/context with a
  prime-order base point and subgroup target, proving existence and uniqueness
  of the discrete log in `ZMod r`.

Every positive certificate field carries its proof.  The file is an interface
and arithmetic-soundness layer only; it does not assert an attack, a practical
break, or a security conclusion.
-/

namespace ECDLPChecklist

/-! ## 1. Short-Weierstrass parameter record -/

/-- Nonsingular short Weierstrass curve parameters `y² = x³ + a*x + b` over
the prime field `F_p = ZMod p`, using the standard discriminant obstruction
`4*a³ + 27*b² ≠ 0`. -/
structure ShortWeierstrassCurve (p : ℕ) [Fact p.Prime] where
  a : ZMod p
  b : ZMod p
  nonsingular : (4 : ZMod p) * a ^ 3 + (27 : ZMod p) * b ^ 2 ≠ 0

/-! ## 2. Prime-order subgroup certificate -/

/-- A proof-carrying prime-order subgroup certificate: a nonzero base point `base`
annihilated by a prime `r`.  The actual order equality, cyclic equivalence and
scalar injectivity are derived below, not stored as redundant hypotheses. -/
structure PrimeOrderSubgroupCertificate (G : Type*) [AddCommGroup G] (r : ℕ) where
  base : G
  r_prime : Nat.Prime r
  base_ne_zero : base ≠ 0
  r_nsmul_base : r • base = 0

namespace PrimeOrderSubgroupCertificate

variable {G : Type*} [AddCommGroup G] {r : ℕ}

/-- The certified base point has exact additive order `r`. -/
theorem base_addOrderOf_eq (C : PrimeOrderSubgroupCertificate G r) :
    addOrderOf C.base = r := by
  have hdvd : addOrderOf C.base ∣ r :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr C.r_nsmul_base
  rcases C.r_prime.eq_one_or_self_of_dvd (addOrderOf C.base) hdvd with h1 | hself
  · have hzero : (1 : ℕ) • C.base = 0 := by
      rw [← h1]
      exact addOrderOf_nsmul_eq_zero C.base
    simp only [one_nsmul] at hzero
    exact absurd hzero C.base_ne_zero
  · exact hself

/-- Integer multiples of the base point vanish exactly at multiples of `r`. -/
theorem nsmul_eq_zero_iff (C : PrimeOrderSubgroupCertificate G r) {k : ℕ} :
    k • C.base = 0 ↔ r ∣ k := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, C.base_addOrderOf_eq]

/-- Integer scalar multiples of the base point vanish exactly at multiples of `r`. -/
theorem zsmul_eq_zero_iff (C : PrimeOrderSubgroupCertificate G r) {k : ℤ} :
    k • C.base = 0 ↔ (r : ℤ) ∣ k := by
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero, C.base_addOrderOf_eq]

private theorem mem_zmultiples_gen (C : PrimeOrderSubgroupCertificate G r) :
    ∀ x : AddSubgroup.zmultiples C.base,
      x ∈ AddSubgroup.zmultiples
        (⟨C.base, AddSubgroup.mem_zmultiples C.base⟩ :
          AddSubgroup.zmultiples C.base) := by
  intro x
  rcases x with ⟨xval, hx⟩
  rw [AddSubgroup.mem_zmultiples_iff] at hx ⊢
  rcases hx with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  apply Subtype.ext
  simpa using hk

/-- The additive equivalence `ZMod r ≃+ zmultiples base` induced by the
certified base point. -/
noncomputable def toZModAddEquiv (C : PrimeOrderSubgroupCertificate G r) :
    ZMod r ≃+ AddSubgroup.zmultiples C.base :=
  zmodAddEquivOfGenerator
    (G := AddSubgroup.zmultiples C.base)
    (g := ⟨C.base, AddSubgroup.mem_zmultiples C.base⟩)
    C.mem_zmultiples_gen
    (by rw [Nat.card_zmultiples, C.base_addOrderOf_eq])

/-- On every residue class `n : ZMod r`, the cyclic equivalence returns the
integer multiple `n.val • base`. -/
@[simp] theorem toZModAddEquiv_apply_coe (C : PrimeOrderSubgroupCertificate G r)
    (n : ZMod r) :
    ((C.toZModAddEquiv n : AddSubgroup.zmultiples C.base) : G) =
      n.val • C.base := by
  have : NeZero r := ⟨C.r_prime.ne_zero⟩
  let g : AddSubgroup.zmultiples C.base :=
    ⟨C.base, AddSubgroup.mem_zmultiples C.base⟩
  have h := zmodAddEquivOfGenerator_apply_intCast
    (G := AddSubgroup.zmultiples C.base)
    (g := g) C.mem_zmultiples_gen
    (by rw [Nat.card_zmultiples, C.base_addOrderOf_eq])
    (n.val : ℤ)
  have hn : ((n.val : ℤ) : ZMod r) = n := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hn] at h
  have h' := congrArg Subtype.val h
  rw [← natCast_zsmul C.base n.val]
  simpa [toZModAddEquiv, g] using h'

/-- Scalar multiplication by `ZMod r` at the certified base point is injective. -/
theorem zmod_nsmul_injective (C : PrimeOrderSubgroupCertificate G r) :
    Function.Injective (fun n : ZMod r => n.val • C.base) := by
  intro m n hmn
  apply C.toZModAddEquiv.injective
  apply Subtype.ext
  simpa using hmn

/-- Every element of `zmultiples base` has a unique `ZMod r` coordinate. -/
theorem exists_unique_zmod_eq_of_mem_zmultiples
    (C : PrimeOrderSubgroupCertificate G r) {x : G}
    (hx : x ∈ AddSubgroup.zmultiples C.base) :
    ∃! n : ZMod r, n.val • C.base = x := by
  let x' : AddSubgroup.zmultiples C.base := ⟨x, hx⟩
  let n : ZMod r := C.toZModAddEquiv.symm x'
  have hn : n.val • C.base = x := by
    have hval := congrArg Subtype.val (C.toZModAddEquiv.apply_symm_apply x')
    rw [C.toZModAddEquiv_apply_coe] at hval
    exact hval
  refine ⟨n, hn, ?_⟩
  intro m hm
  exact C.zmod_nsmul_injective (hm.trans hn.symm)

/-- The certified cyclic subgroup has cardinality `r`. -/
theorem nat_card_zmultiples (C : PrimeOrderSubgroupCertificate G r) :
    Nat.card (AddSubgroup.zmultiples C.base) = r := by
  rw [Nat.card_zmultiples, C.base_addOrderOf_eq]

/-- In a finite ambient group, the certified prime order `r` divides the group
cardinality by Lagrange's theorem. -/
theorem r_dvd_card [Fintype G] (C : PrimeOrderSubgroupCertificate G r) :
    r ∣ Fintype.card G := by
  have hcard : Fintype.card (AddSubgroup.zmultiples C.base) = r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, C.base_addOrderOf_eq]
  have hdvd : Nat.card (AddSubgroup.zmultiples C.base) ∣ Nat.card G := by
    simpa [AddSubgroup.card_top] using
      (AddSubgroup.card_dvd_of_le (H := AddSubgroup.zmultiples C.base)
        (K := ⊤) le_top)
  have hdvdF : Fintype.card (AddSubgroup.zmultiples C.base) ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using hdvd
  rw [← hcard]
  exact hdvdF

end PrimeOrderSubgroupCertificate

/-! ## 3. Order and cofactor factorization certificates -/

/-- A certificate that `n` is the product of a list of primes. -/
structure FactorizationCertificate (n : ℕ) where
  factors : List ℕ
  factors_prime : ∀ q ∈ factors, q.Prime
  product_eq : factors.prod = n

namespace FactorizationCertificate

private theorem mem_of_prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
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
          (mem_of_prime_dvd_list_prod hq
            (fun x hx => hprime x (by simp [hx])) ht)

private theorem list_prod_pos_of_forall_prime :
    ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → 0 < l.prod
  | [], _ => by simp
  | a :: t, h => by
      rw [List.prod_cons]
      exact Nat.mul_pos (h a (by simp)).pos
        (list_prod_pos_of_forall_prime t (fun q hq => h q (by simp [hq])))

/-- The certified integer is positive. -/
theorem pos (F : FactorizationCertificate n) : 0 < n := by
  rw [← F.product_eq]
  exact list_prod_pos_of_forall_prime F.factors F.factors_prime

/-- The certified integer is nonzero. -/
theorem ne_zero (F : FactorizationCertificate n) : n ≠ 0 := F.pos.ne'

/-- A prime divides the certified integer iff it occurs in the certified factor
list. -/
theorem prime_dvd_iff_mem (F : FactorizationCertificate n) {q : ℕ} (hq : q.Prime) :
    q ∣ n ↔ q ∈ F.factors := by
  constructor
  · intro hdvd
    have hdvd' : q ∣ F.factors.prod := by
      rwa [F.product_eq]
    exact mem_of_prime_dvd_list_prod hq F.factors_prime hdvd'
  · intro hmem
    have hdvd' : q ∣ F.factors.prod := List.dvd_prod hmem
    rwa [F.product_eq] at hdvd'

/-- Every prime divisor listed in the factorization is at most the supplied
bound. -/
theorem prime_dvd_le_of_bound (F : FactorizationCertificate n) {B : ℕ}
    (hB : ∀ q ∈ F.factors, q ≤ B) {q : ℕ} (hq : q.Prime) (hdvd : q ∣ n) :
    q ≤ B :=
  hB q ((F.prime_dvd_iff_mem hq).mp hdvd)

end FactorizationCertificate

/-- A proof-carrying exact cofactor decomposition `N = r * c` with prime `r`. -/
structure CofactorDecompositionCertificate (N r c : ℕ) where
  group_order_eq : N = r * c
  subgroup_order_prime : Nat.Prime r
  cofactor_pos : 0 < c

namespace CofactorDecompositionCertificate

variable {N r c : ℕ}

/-- The certified prime subgroup order divides the certified group order. -/
theorem r_dvd_group_order (C : CofactorDecompositionCertificate N r c) : r ∣ N := by
  rw [C.group_order_eq]
  exact dvd_mul_right r c

/-- The certified cofactor divides the certified group order. -/
theorem c_dvd_group_order (C : CofactorDecompositionCertificate N r c) : c ∣ N := by
  rw [C.group_order_eq]
  exact dvd_mul_left c r

/-- The cofactor is nonzero. -/
theorem cofactor_ne_zero (C : CofactorDecompositionCertificate N r c) : c ≠ 0 :=
  C.cofactor_pos.ne'

/-- The certified group order is positive. -/
theorem group_order_pos (C : CofactorDecompositionCertificate N r c) : 0 < N := by
  rw [C.group_order_eq]
  exact Nat.mul_pos C.subgroup_order_prime.pos C.cofactor_pos

end CofactorDecompositionCertificate

/-- A finite-group order interface bundling an exact prime factorization of
`Fintype.card G` and a cofactor decomposition `Fintype.card G = r * c`. -/
structure GroupOrderCertificate (G : Type*) [AddCommGroup G] [Fintype G]
    (r c : ℕ) where
  factorization : FactorizationCertificate (Fintype.card G)
  cofactor : CofactorDecompositionCertificate (Fintype.card G) r c

namespace GroupOrderCertificate

variable {G : Type*} [AddCommGroup G] [Fintype G] {r c : ℕ}

/-- Exact group order factorization. -/
theorem card_eq_mul (O : GroupOrderCertificate G r c) :
    Fintype.card G = r * c := O.cofactor.group_order_eq

/-- The prime subgroup order divides the finite group cardinality. -/
theorem r_dvd_card (O : GroupOrderCertificate G r c) : r ∣ Fintype.card G :=
  O.cofactor.r_dvd_group_order

/-- The cofactor divides the finite group cardinality. -/
theorem c_dvd_card (O : GroupOrderCertificate G r c) : c ∣ Fintype.card G :=
  O.cofactor.c_dvd_group_order

/-- A prime divides the finite group cardinality iff it is in the certified
factor list. -/
theorem prime_dvd_card_iff_mem (O : GroupOrderCertificate G r c) {q : ℕ}
    (hq : q.Prime) : q ∣ Fintype.card G ↔ q ∈ O.factorization.factors :=
  O.factorization.prime_dvd_iff_mem hq

end GroupOrderCertificate

/-! ## 4. Exact embedding-degree certificate -/

/-- An exact minimal embedding-degree certificate: `degree` is the least
positive exponent with `p^degree ≡ 1 (mod r)`, where `r` is prime. -/
structure EmbeddingDegreeCertificate (p r : ℕ) where
  degree : ℕ
  r_prime : Nat.Prime r
  degree_pos : 0 < degree
  p_pow_eq_one : (p : ZMod r) ^ degree = 1
  minimal : ∀ k : ℕ, 0 < k → k < degree → (p : ZMod r) ^ k ≠ 1

namespace EmbeddingDegreeCertificate

variable {p r : ℕ}

/-- The certified embedding degree equals `orderOf (p : ZMod r)`. -/
theorem orderOf_p_eq_degree (E : EmbeddingDegreeCertificate p r) :
    orderOf (p : ZMod r) = E.degree := by
  have hdvd : orderOf (p : ZMod r) ∣ E.degree :=
    orderOf_dvd_of_pow_eq_one E.p_pow_eq_one
  have hordpos : 0 < orderOf (p : ZMod r) :=
    Nat.pos_of_dvd_of_pos hdvd E.degree_pos
  have hle : orderOf (p : ZMod r) ≤ E.degree :=
    Nat.le_of_dvd E.degree_pos hdvd
  have hge : E.degree ≤ orderOf (p : ZMod r) := by
    by_contra hnot
    have hlt : orderOf (p : ZMod r) < E.degree := Nat.lt_of_not_ge hnot
    exact E.minimal (orderOf (p : ZMod r)) hordpos hlt
      (pow_orderOf_eq_one (p : ZMod r))
  exact le_antisymm hle hge

/-- `p^k ≡ 1 (mod r)` iff the certified embedding degree divides `k`. -/
theorem pow_eq_one_iff {k : ℕ} (E : EmbeddingDegreeCertificate p r) :
    (p : ZMod r) ^ k = 1 ↔ E.degree ∣ k := by
  rw [← orderOf_dvd_iff_pow_eq_one, E.orderOf_p_eq_degree]

/-- No positive exponent below the certified degree gives `1`. -/
theorem pow_ne_one_of_lt (E : EmbeddingDegreeCertificate p r) {k : ℕ}
    (hk0 : 0 < k) (hklt : k < E.degree) : (p : ZMod r) ^ k ≠ 1 :=
  E.minimal k hk0 hklt

/-- Embedding degree one is equivalent to `p ≡ 1 (mod r)`. -/
theorem eq_one_iff_degree_eq_one (E : EmbeddingDegreeCertificate p r) :
    (p : ZMod r) = 1 ↔ E.degree = 1 := by
  constructor
  · intro h
    have hpow : (p : ZMod r) ^ 1 = 1 := by simpa using h
    exact Nat.eq_one_of_dvd_one (E.pow_eq_one_iff.mp hpow)
  · intro hd
    have hpow : (p : ZMod r) ^ E.degree = 1 := E.p_pow_eq_one
    rw [hd] at hpow
    simpa using hpow

/-- When `p` is coprime to the prime `r`, the embedding degree divides
`r - 1` by Fermat's little theorem. -/
theorem degree_dvd_pred (E : EmbeddingDegreeCertificate p r) (hcop : ¬ r ∣ p) :
    E.degree ∣ r - 1 := by
  have : Fact r.Prime := ⟨E.r_prime⟩
  have hp_ne : (p : ZMod r) ≠ 0 := by
    intro h0
    exact hcop ((ZMod.natCast_eq_zero_iff p r).mp h0)
  have hdvd : orderOf (p : ZMod r) ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp_ne)
  rwa [E.orderOf_p_eq_degree] at hdvd

/-- The certified exponent gives an explicit divisibility `r ∣ p^degree - 1`
for positive `p`. -/
theorem dvd_pow_sub_one (E : EmbeddingDegreeCertificate p r) (hp : 1 ≤ p) :
    r ∣ p ^ E.degree - 1 := by
  have hcast : ((p ^ E.degree : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
    simpa using E.p_pow_eq_one
  have hmod : p ^ E.degree ≡ 1 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff (p ^ E.degree) 1 r).mp hcast
  exact (Nat.modEq_iff_dvd'
    (Nat.one_le_pow E.degree p hp)).mp hmod.symm

/-- Existence of a positive exponent `k ≤ K` with `p^k ≡ 1 (mod r)`. -/
def HasSmallEmbeddingDegree (p r K : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ (p : ZMod r) ^ k = 1

/-- A small embedding degree exists up to bound `K` iff the exact certified
degree is at most `K`. -/
theorem hasSmallEmbeddingDegree_iff (E : EmbeddingDegreeCertificate p r) (K : ℕ) :
    HasSmallEmbeddingDegree p r K ↔ E.degree ≤ K := by
  constructor
  · rintro ⟨k, hk0, hkK, hpow⟩
    have hdvd : E.degree ∣ k := E.pow_eq_one_iff.mp hpow
    exact (Nat.le_of_dvd hk0 hdvd).trans hkK
  · intro hle
    exact ⟨E.degree, E.degree_pos, hle, E.p_pow_eq_one⟩

/-- Absence of a small embedding degree up to `K` iff `K < degree`. -/
theorem not_hasSmallEmbeddingDegree_iff (E : EmbeddingDegreeCertificate p r) (K : ℕ) :
    ¬ HasSmallEmbeddingDegree p r K ↔ K < E.degree := by
  rw [E.hasSmallEmbeddingDegree_iff K, Nat.not_le]

/-- Construct an exact embedding-degree certificate from the power identity and
prime-divisor checks of the candidate degree, matching large-curve certificate
practice. -/
noncomputable def of_prime_divisor_checks (p r k : ℕ) (hr : Nat.Prime r) (hkpos : 0 < k)
    (hpow : (p : ZMod r) ^ k = 1)
    (hchecks : ∀ q : ℕ, q.Prime → q ∣ k →
      (p : ZMod r) ^ (k / q) ≠ 1) :
    EmbeddingDegreeCertificate p r := by
  refine ⟨k, hr, hkpos, hpow, ?_⟩
  have horder : orderOf (p : ZMod r) = k :=
    orderOf_eq_of_pow_and_pow_div_prime hpow hchecks
  intro m hm0 hmlt hmpow
  have hdvd : k ∣ m := by
    rw [← horder]
    exact orderOf_dvd_of_pow_eq_one hmpow
  have hle : k ≤ m := Nat.le_of_dvd hm0 hdvd
  omega

end EmbeddingDegreeCertificate

/-! ## 5. Generic prime-field ECDLP context -/

/-- An abstract prime-field ECDLP context: short-Weierstrass parameters over
`F_p`, a certified prime-order base point, and a target in its cyclic subgroup.
The additive group `G` is intended to be the rational point group of the curve. -/
structure PrimeFieldECDLPContext (G : Type*) [AddCommGroup G]
    (p r : ℕ) [Fact p.Prime] where
  curve : ShortWeierstrassCurve p
  subgroup : PrimeOrderSubgroupCertificate G r
  target : G
  target_mem : ∃ n : ZMod r, n.val • subgroup.base = target

/-- The explicit discrete-log relation `n.val • P = Q` in a subgroup of order
`r`.  Uniqueness of `n` is proved when `P` has order `r`. -/
def IsDiscreteLog {G : Type*} [AddCommGroup G] (P Q : G) (r : ℕ) (n : ZMod r) :
    Prop :=
  n.val • P = Q

namespace PrimeFieldECDLPContext

variable {G : Type*} [AddCommGroup G] {p r : ℕ} [Fact p.Prime]

/-- The context's base point has exact order `r`. -/
theorem base_order (C : PrimeFieldECDLPContext G p r) :
    addOrderOf C.subgroup.base = r :=
  C.subgroup.base_addOrderOf_eq

/-- The target belongs to the certified cyclic subgroup. -/
theorem target_mem_zmultiples (C : PrimeFieldECDLPContext G p r) :
    C.target ∈ AddSubgroup.zmultiples C.subgroup.base := by
  rcases C.target_mem with ⟨n, hn⟩
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨(n.val : ℤ), ?_⟩
  simpa using hn

/-- Every context has a unique discrete logarithm in `ZMod r`. -/
theorem exists_unique_dlog (C : PrimeFieldECDLPContext G p r) :
    ∃! n : ZMod r, IsDiscreteLog C.subgroup.base C.target r n := by
  rcases C.target_mem with ⟨n, hn⟩
  refine ⟨n, hn, ?_⟩
  intro m hm
  exact C.subgroup.zmod_nsmul_injective (hm.trans hn.symm)

/-- The canonical discrete-log coordinate of the context target. -/
noncomputable def dlog (C : PrimeFieldECDLPContext G p r) : ZMod r :=
  Classical.choose C.exists_unique_dlog

/-- The canonical discrete-log coordinate satisfies the ECDLP relation. -/
theorem dlog_spec (C : PrimeFieldECDLPContext G p r) :
    IsDiscreteLog C.subgroup.base C.target r C.dlog :=
  (Classical.choose_spec C.exists_unique_dlog).1

/-- Any valid discrete logarithm equals the canonical coordinate. -/
theorem dlog_unique (C : PrimeFieldECDLPContext G p r) {n : ZMod r}
    (hn : IsDiscreteLog C.subgroup.base C.target r n) : n = C.dlog :=
  (Classical.choose_spec C.exists_unique_dlog).2 n hn

/-- Characterization of the canonical coordinate. -/
theorem isDiscreteLog_iff_dlog (C : PrimeFieldECDLPContext G p r) {n : ZMod r} :
    IsDiscreteLog C.subgroup.base C.target r n ↔ n = C.dlog := by
  constructor
  · exact C.dlog_unique
  · intro h
    rw [h]
    exact C.dlog_spec

/-- The certified cyclic subgroup has cardinality `r`. -/
theorem subgroup_nat_card (C : PrimeFieldECDLPContext G p r) :
    Nat.card (AddSubgroup.zmultiples C.subgroup.base) = r :=
  C.subgroup.nat_card_zmultiples

/-- In a finite ambient group, the prime order `r` divides the group
cardinality. -/
theorem r_dvd_card [Fintype G] (C : PrimeFieldECDLPContext G p r) :
    r ∣ Fintype.card G :=
  C.subgroup.r_dvd_card

end PrimeFieldECDLPContext

end ECDLPChecklist
