import Mathlib

/-!
# Aggregate ECDLP report card with structural-finding soundness

This standalone Lean 4 + Mathlib file defines an aggregate, curve-agnostic
`ECDLPReportCard` bundling:

* a prime-field ECDLP context (short-Weierstrass parameters, prime-order base
  point, subgroup target, and unique `ZMod r` discrete log);
* a finite-group order/cofactor/factorization certificate;
* an exact minimal embedding-degree certificate;
* a list of typed, proof-carrying structural findings (anomalous/trace-zero
  order, small embedding degree, smooth order, scalar automorphism, rational
  torsion, trace/twist order arithmetic, and Frobenius-eigenvalue root).

`ECDLPReportCard.sound` proves that the context has a unique discrete log, the
group-order arithmetic and embedding-degree statements hold, and every finding
in the card has its stated mathematical property.  The card is a structured
record of proved arithmetic/structural facts only; completing a card is not a
security proof.
-/

namespace ECDLPReportCardLayer

universe u

/-! ## 1. Core context and parameter certificates -/

structure ShortWeierstrassCurve (p : ℕ) [Fact p.Prime] where
  a : ZMod p
  b : ZMod p
  nonsingular : (4 : ZMod p) * a ^ 3 + (27 : ZMod p) * b ^ 2 ≠ 0

structure PrimeOrderSubgroupCertificate (G : Type u) [AddCommGroup G] (r : ℕ) where
  base : G
  r_prime : Nat.Prime r
  base_ne_zero : base ≠ 0
  r_nsmul_base : r • base = 0

namespace PrimeOrderSubgroupCertificate

variable {G : Type u} [AddCommGroup G] {r : ℕ}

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

theorem zmod_nsmul_injective (C : PrimeOrderSubgroupCertificate G r) :
    Function.Injective (fun n : ZMod r => n.val • C.base) := by
  intro m n hmn
  have : NeZero r := ⟨C.r_prime.ne_zero⟩
  have hz : (m.val : ℤ) • C.base = (n.val : ℤ) • C.base := by
    rw [natCast_zsmul, natCast_zsmul]
    exact hmn
  have hsub : ((n.val : ℤ) - (m.val : ℤ)) • C.base = 0 := by
    rw [sub_zsmul, hz]
    simp
  have hdvd : (r : ℤ) ∣ ((n.val : ℤ) - (m.val : ℤ)) := by
    have hdvd0 : ((addOrderOf C.base : ℤ) ∣ ((n.val : ℤ) - (m.val : ℤ))) :=
      addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
    rw [C.base_addOrderOf_eq] at hdvd0
    exact hdvd0
  have hint : ((m.val : ℤ) : ZMod r) = ((n.val : ℤ) : ZMod r) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (m.val : ℤ) (n.val : ℤ) r).mpr hdvd
  simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using hint

end PrimeOrderSubgroupCertificate

/-- Explicit discrete-log relation `n.val • P = Q`. -/
def IsDiscreteLog {G : Type u} [AddCommGroup G] (P Q : G) (r : ℕ) (n : ZMod r) :
    Prop :=
  n.val • P = Q

structure PrimeFieldECDLPContext (G : Type u) [AddCommGroup G]
    (p r : ℕ) [Fact p.Prime] where
  curve : ShortWeierstrassCurve p
  subgroup : PrimeOrderSubgroupCertificate G r
  target : G
  target_mem : ∃ n : ZMod r, n.val • subgroup.base = target

namespace PrimeFieldECDLPContext

variable {G : Type u} [AddCommGroup G] {p r : ℕ} [Fact p.Prime]

theorem exists_unique_dlog (C : PrimeFieldECDLPContext G p r) :
    ∃! n : ZMod r, IsDiscreteLog C.subgroup.base C.target r n := by
  rcases C.target_mem with ⟨n, hn⟩
  refine ⟨n, hn, ?_⟩
  intro m hm
  exact C.subgroup.zmod_nsmul_injective (hm.trans hn.symm)

noncomputable def dlog (C : PrimeFieldECDLPContext G p r) : ZMod r :=
  Classical.choose C.exists_unique_dlog

theorem dlog_spec (C : PrimeFieldECDLPContext G p r) :
    IsDiscreteLog C.subgroup.base C.target r C.dlog :=
  (Classical.choose_spec C.exists_unique_dlog).1

theorem dlog_unique (C : PrimeFieldECDLPContext G p r) {n : ZMod r}
    (hn : IsDiscreteLog C.subgroup.base C.target r n) : n = C.dlog :=
  (Classical.choose_spec C.exists_unique_dlog).2 n hn

end PrimeFieldECDLPContext

/-- Finite-group order, cofactor, and prime-factorization certificate. -/
structure GroupOrderCertificate (G : Type u) [AddCommGroup G] [Fintype G]
    (r c : ℕ) where
  factors : List ℕ
  factors_prime : ∀ q ∈ factors, q.Prime
  factors_prod : factors.prod = Fintype.card G
  card_eq : Fintype.card G = r * c
  r_prime : Nat.Prime r
  cofactor_pos : 0 < c

namespace GroupOrderCertificate

variable {G : Type u} [AddCommGroup G] [Fintype G] {r c : ℕ}

theorem card_eq_mul (O : GroupOrderCertificate G r c) :
    Fintype.card G = r * c := O.card_eq

theorem r_dvd_card (O : GroupOrderCertificate G r c) : r ∣ Fintype.card G := by
  rw [O.card_eq]
  exact dvd_mul_right r c

theorem factors_prod_eq (O : GroupOrderCertificate G r c) :
    O.factors.prod = Fintype.card G := O.factors_prod

end GroupOrderCertificate

/-- Exact minimal embedding-degree certificate `degree = ord_r(p)`. -/
structure EmbeddingDegreeCertificate (p r : ℕ) where
  degree : ℕ
  r_prime : Nat.Prime r
  degree_pos : 0 < degree
  p_pow_eq_one : (p : ZMod r) ^ degree = 1
  minimal : ∀ k : ℕ, 0 < k → k < degree → (p : ZMod r) ^ k ≠ 1

namespace EmbeddingDegreeCertificate

variable {p r : ℕ}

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

end EmbeddingDegreeCertificate

/-! ## 2. Structural finding witnesses -/

def FrobeniusTrace (p order : ℕ) : ℤ := (p : ℤ) + 1 - (order : ℤ)

structure AnomalousOrderWitness (p order : ℕ) where
  p_prime : Nat.Prime p
  order_eq : order = p

theorem anomalous_trace_eq_one {p order : ℕ}
    (w : AnomalousOrderWitness p order) : FrobeniusTrace p order = 1 := by
  unfold FrobeniusTrace
  rw [w.order_eq]
  ring

structure TraceZeroOrderWitness (p order : ℕ) where
  p_prime : Nat.Prime p
  order_eq : order = p + 1

theorem trace_zero_trace_eq_zero {p order : ℕ}
    (w : TraceZeroOrderWitness p order) : FrobeniusTrace p order = 0 := by
  unfold FrobeniusTrace
  rw [w.order_eq, Nat.cast_add, Nat.cast_one]
  ring

def HasSmallEmbedding (p r K : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ (p : ZMod r) ^ k = 1

structure SmallEmbeddingWitness (p r K : ℕ) where
  r_prime : Nat.Prime r
  exponent : ℕ
  exponent_pos : 0 < exponent
  exponent_le : exponent ≤ K
  pow_eq_one : (p : ZMod r) ^ exponent = 1

theorem SmallEmbeddingWitness.sound {p r K : ℕ}
    (w : SmallEmbeddingWitness p r K) : HasSmallEmbedding p r K :=
  ⟨w.exponent, w.exponent_pos, w.exponent_le, w.pow_eq_one⟩

def IsSmoothOrder (N B : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ N → q ≤ B

structure SmoothOrderWitness (N B : ℕ) where
  factors : List ℕ
  factors_prime : ∀ q ∈ factors, q.Prime
  product_eq : factors.prod = N
  factors_le : ∀ q ∈ factors, q ≤ B

private theorem smooth_prime_mem {q : ℕ} (hq : q.Prime) :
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
          (smooth_prime_mem hq (fun x hx => hprime x (by simp [hx])) ht)

theorem SmoothOrderWitness.sound {N B : ℕ} (w : SmoothOrderWitness N B) :
    IsSmoothOrder N B := by
  intro q hq hdvd
  have hdvd' : q ∣ w.factors.prod := by rwa [w.product_eq]
  exact w.factors_le q (smooth_prime_mem hq w.factors_prime hdvd')

structure ScalarAutomorphismWitness (r degree : ℕ) where
  r_prime : Nat.Prime r
  degree_pos : 0 < degree
  zeta : (ZMod r)ˣ
  zeta_order : orderOf zeta = degree

theorem ScalarAutomorphismWitness.sound {r degree : ℕ}
    (w : ScalarAutomorphismWitness r degree) :
    ∃ zeta : (ZMod r)ˣ, orderOf zeta = degree :=
  ⟨w.zeta, w.zeta_order⟩

structure RationalTorsionWitness (G : Type u) [AddCommGroup G] (m : ℕ) where
  point : G
  order_eq : addOrderOf point = m
  order_gt_one : 1 < m

theorem RationalTorsionWitness.sound {G : Type u} [AddCommGroup G] {m : ℕ}
    (w : RationalTorsionWitness G m) :
    ∃ P : G, addOrderOf P = m :=
  ⟨w.point, w.order_eq⟩

def TwistOrderFromTrace (p : ℕ) (trace : ℤ) : ℤ := (p : ℤ) + 1 + trace

structure TwistOrderCertificate (p : ℕ) (trace : ℤ) (twistOrder : ℕ) where
  exact_order : (twistOrder : ℤ) = TwistOrderFromTrace p trace
  twist_order_pos : 0 < twistOrder
  hasse_trace_sq : trace ^ 2 ≤ 4 * (p : ℤ)

theorem TwistOrderCertificate.sound {p : ℕ} {trace : ℤ} {twistOrder : ℕ}
    (w : TwistOrderCertificate p trace twistOrder) :
    (twistOrder : ℤ) = TwistOrderFromTrace p trace :=
  w.exact_order

def HasFrobeniusRoot (p : ℕ) (trace : ℤ) (ell : ℕ) : Prop :=
  ∃ r : ZMod ell, r ^ 2 - (trace : ZMod ell) * r + (p : ZMod ell) = 0

structure FrobeniusEigenvalueWitness (p : ℕ) (trace : ℤ) (ell : ℕ) where
  ell_prime : Nat.Prime ell
  root : ZMod ell
  char_poly_root :
    root ^ 2 - (trace : ZMod ell) * root + (p : ZMod ell) = 0

theorem FrobeniusEigenvalueWitness.sound {p : ℕ} {trace : ℤ} {ell : ℕ}
    (w : FrobeniusEigenvalueWitness p trace ell) :
    HasFrobeniusRoot p trace ell :=
  ⟨w.root, w.char_poly_root⟩

/-- Structural smooth-divisor witness for the odd-prime norm-1 torus
(`d ∣ p + 1` with prime factor list). -/
def IsTorusDivisorWitness (p d : ℕ) (factors : List ℕ) : Prop :=
  p ≠ 2 ∧ 0 < d ∧ d ∣ p + 1 ∧ factors.prod = d ∧
    ∀ q ∈ factors, q.Prime

structure TorusDivisorWitness (p d : ℕ) where
  p_odd : p ≠ 2
  d_pos : 0 < d
  d_dvd : d ∣ p + 1
  factors : List ℕ
  factors_prime : ∀ q ∈ factors, q.Prime
  factors_prod : factors.prod = d

theorem TorusDivisorWitness.sound {p d : ℕ} (w : TorusDivisorWitness p d) :
    IsTorusDivisorWitness p d w.factors :=
  ⟨w.p_odd, w.d_pos, w.d_dvd, w.factors_prod, w.factors_prime⟩

/-! ## 3. Typed findings and aggregate report card -/

inductive Finding (G : Type u) [AddCommGroup G] where
  | anomalousOrder (p order : ℕ) (w : AnomalousOrderWitness p order)
  | traceZeroOrder (p order : ℕ) (w : TraceZeroOrderWitness p order)
  | smallEmbedding (p r K : ℕ) (w : SmallEmbeddingWitness p r K)
  | smoothOrder (N B : ℕ) (w : SmoothOrderWitness N B)
  | scalarAutomorphism (r degree : ℕ) (w : ScalarAutomorphismWitness r degree)
  | rationalTorsion (m : ℕ) (w : RationalTorsionWitness G m)
  | twistOrder (p : ℕ) (trace : ℤ) (tw : ℕ)
      (w : TwistOrderCertificate p trace tw)
  | frobeniusRoot (p : ℕ) (trace : ℤ) (ell : ℕ)
      (w : FrobeniusEigenvalueWitness p trace ell)
  | torusDivisor (p d : ℕ) (w : TorusDivisorWitness p d)
  | excluded (statement : Prop) (proof : ¬ statement)

def Finding.Sound {G : Type u} [AddCommGroup G] : Finding G → Prop
  | .anomalousOrder p order _ => FrobeniusTrace p order = 1
  | .traceZeroOrder p order _ => FrobeniusTrace p order = 0
  | .smallEmbedding p r K _ => HasSmallEmbedding p r K
  | .smoothOrder N B _ => IsSmoothOrder N B
  | .scalarAutomorphism r degree _ =>
      ∃ zeta : (ZMod r)ˣ, orderOf zeta = degree
  | .rationalTorsion m _ => ∃ P : G, addOrderOf P = m
  | .twistOrder p trace tw _ =>
      (tw : ℤ) = TwistOrderFromTrace p trace
  | .frobeniusRoot p trace ell _ => HasFrobeniusRoot p trace ell
  | .torusDivisor p d w => IsTorusDivisorWitness p d w.factors
  | .excluded statement _ => ¬ statement

theorem Finding.sound {G : Type u} [AddCommGroup G] :
    (f : Finding G) → f.Sound
  | .anomalousOrder _ _ w => anomalous_trace_eq_one w
  | .traceZeroOrder _ _ w => trace_zero_trace_eq_zero w
  | .smallEmbedding _ _ _ w => SmallEmbeddingWitness.sound w
  | .smoothOrder _ _ w => SmoothOrderWitness.sound w
  | .scalarAutomorphism _ _ w => ScalarAutomorphismWitness.sound w
  | .rationalTorsion _ w => RationalTorsionWitness.sound w
  | .twistOrder _ _ _ w => TwistOrderCertificate.sound w
  | .frobeniusRoot _ _ _ w => FrobeniusEigenvalueWitness.sound w
  | .torusDivisor _ _ w => TorusDivisorWitness.sound w
  | .excluded _ h => h

/-- Aggregate generic ECDLP report card. -/
structure ECDLPReportCard (G : Type u) [AddCommGroup G] [Fintype G]
    (p r c : ℕ) [Fact p.Prime] where
  context : PrimeFieldECDLPContext G p r
  order : GroupOrderCertificate G r c
  embedding : Option (EmbeddingDegreeCertificate p r)
  findings : List (Finding G)

namespace ECDLPReportCard

variable {G : Type u} [AddCommGroup G] [Fintype G]
  {p r c : ℕ} [Fact p.Prime]

/-- Soundness of an aggregate report card: unique discrete log, exact group
order/cofactor arithmetic, exact embedding order, and every listed structural
finding has its stated mathematical property. -/
theorem sound (R : ECDLPReportCard G p r c) :
    (∃! n : ZMod r, IsDiscreteLog R.context.subgroup.base R.context.target r n) ∧
      addOrderOf R.context.subgroup.base = r ∧
      Fintype.card G = r * c ∧
      (∀ E, R.embedding = some E → orderOf (p : ZMod r) = E.degree) ∧
      ∀ f ∈ R.findings, f.Sound := by
  refine ⟨R.context.exists_unique_dlog,
    R.context.subgroup.base_addOrderOf_eq,
    R.order.card_eq_mul, ?_, ?_⟩
  · intro E hE
    cases hopt : R.embedding with
    | none => simp [hopt] at hE
    | some E' =>
        simp only [hopt, Option.some.injEq] at hE
        subst hE
        exact E'.orderOf_p_eq_degree
  · intro f _
    exact f.sound

/-- The report card's subgroup order divides the finite ambient group order. -/
theorem r_dvd_card (R : ECDLPReportCard G p r c) : r ∣ Fintype.card G :=
  R.order.r_dvd_card

end ECDLPReportCard

/-! ## 4. Non-vacuous tiny report-card example -/

section TinyExample

private instance factPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private def tinyCurve : ShortWeierstrassCurve 5 where
  a := 3
  b := 2
  nonsingular := by decide

private def tinySubgroup : PrimeOrderSubgroupCertificate (ZMod 5) 5 where
  base := 1
  r_prime := by norm_num
  base_ne_zero := by decide
  r_nsmul_base := by decide

private def tinyContext : PrimeFieldECDLPContext (ZMod 5) 5 5 where
  curve := tinyCurve
  subgroup := tinySubgroup
  target := 2
  target_mem := ⟨2, by decide⟩

private def tinyOrder : GroupOrderCertificate (ZMod 5) 5 1 where
  factors := [5]
  factors_prime := by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    norm_num
  factors_prod := by
    rw [ZMod.card 5]
    rfl
  card_eq := by
    rw [ZMod.card 5]
  r_prime := by norm_num
  cofactor_pos := by norm_num

private theorem tinyExcludedSmallEmbedding : ¬ HasSmallEmbedding 5 5 1 := by
  rintro ⟨k, hkpos, hkK, hpow⟩
  have hk1 : k = 1 := by omega
  subst k
  rw [pow_one] at hpow
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := ZMod.natCast_self 5
  exact zero_ne_one (h5.symm.trans hpow)

private def tinyFindings : List (Finding (ZMod 5)) :=
  [ .anomalousOrder 5 5 ⟨by norm_num, rfl⟩,
    .torusDivisor 5 2
      ⟨by norm_num, by norm_num, by norm_num, [2],
        (by
          intro q hq
          simp only [List.mem_singleton] at hq
          subst q
          norm_num),
        rfl⟩,
    .excluded (HasSmallEmbedding 5 5 1) tinyExcludedSmallEmbedding ]

/-- A non-vacuous anomalous report card over `F_5` with no embedding
certificate and with positive, torus-divisor, and excluded findings. -/
private def tinyAnomalousReportCard : ECDLPReportCard (ZMod 5) 5 5 1 where
  context := tinyContext
  order := tinyOrder
  embedding := none
  findings := tinyFindings

theorem tinyAnomalousReportCard_sound :
    (∃! n : ZMod 5, IsDiscreteLog tinyAnomalousReportCard.context.subgroup.base
      tinyAnomalousReportCard.context.target 5 n) ∧
      addOrderOf tinyAnomalousReportCard.context.subgroup.base = 5 ∧
      Fintype.card (ZMod 5) = 5 * 1 ∧
      (∀ E, tinyAnomalousReportCard.embedding = some E →
        orderOf (5 : ZMod 5) = E.degree) ∧
      ∀ f ∈ tinyAnomalousReportCard.findings, f.Sound :=
  tinyAnomalousReportCard.sound

end TinyExample

end ECDLPReportCardLayer
