import Mathlib

/-!
# P-384 explicit quadratic-twist embedding-degree checklist profile

Standalone Lean 4 + Mathlib certificate for the exact embedding degree of
the P-384 quadratic twist (`twistEmbeddingOrder = twistOrder - 1`, 385 bits).
It includes the Lucas primality certificate for `twistOrder`, prime factors of
`twistOrder - 1`, modular power/prime-divisor checks, and the no-small-twist-
embedding consequence below `2^384`.  This is an arithmetic comparison
profile only.
-/

namespace P384TwistChecklist

def p : ℕ :=
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319

def n : ℕ :=
  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643

def twistOrder : ℕ := 2 * p + 2 - n

theorem twistOrder_prime : Nat.Prime twistOrder := by
  unfold twistOrder p n
  primality (cert := .witnesses [
.lucas { root := 2, primeFactors := [2, 61, 15083, 297191, 76152123566553479, 473067492335442271493300927295906676954200039911784049787606885062385680884289589892557] },
.lucas { root := 2, primeFactors := [2, 4297, 9613, 60509, 3134327699, 37081831291, 16864411292623, 52060951900024830751, 463692400718849804323] },
.lucas { root := 2, primeFactors := [2, 3, 97, 1237, 214692087848261] },
.lucas { root := 3, primeFactors := [2, 3, 5, 13, 10023031, 532731547] },
.lucas { root := 7, primeFactors := [2, 6761, 1354841, 4156739] },
.lucas { root := 2, primeFactors := [2, 5, 11, 875803, 1114261] },
.lucas { root := 3, primeFactors := [2, 3, 936911738479] },
.lucas { root := 13, primeFactors := [2, 3, 431, 362301523] },
.lucas { root := 3, primeFactors := [2, 3, 5, 7, 176580149] },
.lucas { root := 2, primeFactors := [2, 103, 2777, 5479] },
.lucas { root := 2, primeFactors := [2, 3, 719, 13721] },
.lucas { root := 3, primeFactors := [2, 3, 11, 1049, 5233] },
.lucas { root := 2, primeFactors := [2, 19, 2323423] },
.lucas { root := 3, primeFactors := [2, 3, 5, 17, 6551] },
.lucas { root := 2, primeFactors := [2, 17, 179, 683] },
.lucas { root := 6, primeFactors := [2, 3, 29, 4451] },
.lucas { root := 6, primeFactors := [2, 5, 33871] },
.lucas { root := 2, primeFactors := [2, 3, 5, 7, 379] },
.lucas { root := 13, primeFactors := [2, 3, 145967] },
.lucas { root := 11, primeFactors := [2, 5, 113, 263] },
.lucas { root := 5, primeFactors := [2, 59, 1237] },
.lucas { root := 2, primeFactors := [2, 7, 2161] },
.lucas { root := 15, primeFactors := [2, 3, 5, 1129] },
.lucas { root := 2, primeFactors := [2, 7541] },
.lucas { root := 3, primeFactors := [2, 5, 7] },
.lucas { root := 2, primeFactors := [2, 3, 89] },
.lucas { root := 2, primeFactors := [2, 5, 13, 29] },
.lucas { root := 3, primeFactors := [2, 5, 13] },
.lucas { root := 17, primeFactors := [2, 5, 131] },
.lucas { root := 3, primeFactors := [2, 3, 11, 83] },
.lucas { root := 10, primeFactors := [2, 3, 109] },
.lucas { root := 2, primeFactors := [2, 5, 89] },
.lucas { root := 5, primeFactors := [2, 3, 179] },
.lucas { root := 3, primeFactors := [2, 347] },
.lucas { root := 23, primeFactors := [2, 3, 5] },
.lucas { root := 2, primeFactors := [2, 3, 103] },
.lucas { root := 11, primeFactors := [2, 3, 47] },
.lucas { root := 3, primeFactors := [2, 131] },
  ])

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

def tq1 : ℕ := 76152123566553479

def tq2 : ℕ :=
  473067492335442271493300927295906676954200039911784049787606885062385680884289589892557

def twistOrderWitnesses : Mathlib.Tactic.Primality.CertMode := .witnesses [
  .lucas { root := 2, primeFactors := [2, 61, 15083, 297191, tq1, tq2] },
  .lucas { root := 2, primeFactors := [2, 4297, 9613, 60509, 3134327699, 37081831291, 16864411292623, 52060951900024830751, 463692400718849804323] },
  .lucas { root := 2, primeFactors := [2, 3, 97, 1237, 214692087848261] },
  .lucas { root := 3, primeFactors := [2, 3, 5, 13, 10023031, 532731547] },
  .lucas { root := 7, primeFactors := [2, 6761, 1354841, 4156739] },
  .lucas { root := 2, primeFactors := [2, 5, 11, 875803, 1114261] },
  .lucas { root := 3, primeFactors := [2, 3, 936911738479] },
  .lucas { root := 13, primeFactors := [2, 3, 431, 362301523] },
  .lucas { root := 3, primeFactors := [2, 3, 5, 7, 176580149] },
  .lucas { root := 2, primeFactors := [2, 103, 2777, 5479] },
  .lucas { root := 2, primeFactors := [2, 3, 719, 13721] },
  .lucas { root := 3, primeFactors := [2, 3, 11, 1049, 5233] },
  .lucas { root := 2, primeFactors := [2, 19, 2323423] },
  .lucas { root := 3, primeFactors := [2, 3, 5, 17, 6551] },
  .lucas { root := 2, primeFactors := [2, 17, 179, 683] },
  .lucas { root := 6, primeFactors := [2, 3, 29, 4451] },
  .lucas { root := 6, primeFactors := [2, 5, 33871] },
  .lucas { root := 2, primeFactors := [2, 3, 5, 7, 379] },
  .lucas { root := 13, primeFactors := [2, 3, 145967] },
  .lucas { root := 11, primeFactors := [2, 5, 113, 263] },
  .lucas { root := 5, primeFactors := [2, 59, 1237] },
  .lucas { root := 2, primeFactors := [2, 7, 2161] },
  .lucas { root := 15, primeFactors := [2, 3, 5, 1129] },
  .lucas { root := 2, primeFactors := [2, 7541] },
  .lucas { root := 3, primeFactors := [2, 5, 7] },
  .lucas { root := 2, primeFactors := [2, 3, 89] },
  .lucas { root := 2, primeFactors := [2, 5, 13, 29] },
  .lucas { root := 3, primeFactors := [2, 5, 13] },
  .lucas { root := 17, primeFactors := [2, 5, 131] },
  .lucas { root := 3, primeFactors := [2, 3, 11, 83] },
  .lucas { root := 10, primeFactors := [2, 3, 109] },
  .lucas { root := 2, primeFactors := [2, 5, 89] },
  .lucas { root := 5, primeFactors := [2, 3, 179] },
  .lucas { root := 3, primeFactors := [2, 347] },
  .lucas { root := 23, primeFactors := [2, 3, 5] },
  .lucas { root := 2, primeFactors := [2, 3, 103] },
  .lucas { root := 11, primeFactors := [2, 3, 47] },
  .lucas { root := 3, primeFactors := [2, 131] },
]

theorem tq1_prime : Nat.Prime tq1 := by
  unfold tq1
  primality (cert := twistOrderWitnesses)

theorem tq2_prime : Nat.Prime tq2 := by
  unfold tq2
  primality (cert := twistOrderWitnesses)

theorem t15083_prime : Nat.Prime 15083 := by
  primality (cert := twistOrderWitnesses)

theorem t297191_prime : Nat.Prime 297191 := by
  primality (cert := twistOrderWitnesses)

def twistEmbeddingOrder : ℕ := twistOrder - 1

def twistEmbeddingOrderFactors : List ℕ := [2, 2, 61, 15083, 297191, tq1, tq2]

theorem twistEmbeddingOrder_factors :
    twistEmbeddingOrder = 2 ^ 2 * 61 * 15083 * 297191 * tq1 * tq2 := by
  unfold twistEmbeddingOrder twistOrder p n tq1 tq2
  decide

theorem twistEmbeddingOrderFactors_prod :
    twistEmbeddingOrderFactors.prod = twistEmbeddingOrder := by
  rw [twistEmbeddingOrder_factors]
  unfold twistEmbeddingOrderFactors
  simp [pow_two]
  ring

theorem twistEmbeddingOrderFactors_prime :
    ∀ q ∈ twistEmbeddingOrderFactors, Nat.Prime q := by
  intro q hq
  simp only [twistEmbeddingOrderFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact t15083_prime
  · exact t297191_prime
  · exact tq1_prime
  · exact tq2_prime

theorem prime_mem_list_of_dvd_prod {q : ℕ} (hq : q.Prime) {l : List ℕ}
    (hl : ∀ p ∈ l, p.Prime) (h : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil =>
      simp at h
      subst h
      exact False.elim (hq.ne_one rfl)
  | cons a t ih =>
      rw [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with h | h
      · have hqa : q = a := (Nat.prime_dvd_prime_iff_eq hq (hl a (by simp))).mp h
        simp [hqa]
      · exact List.mem_cons_of_mem _ (ih (fun p hp => hl p (by simp [hp])) h)

theorem two_pow_384_lt_twistEmbeddingOrder :
    2 ^ 384 < twistEmbeddingOrder := by
  have hpow : (2 : ℕ) ^ 384 = 4096 ^ 32 := by
    rw [show 384 = 12 * 32 by norm_num, pow_mul]
    norm_num
  rw [hpow]
  unfold twistEmbeddingOrder twistOrder p n
  norm_num

theorem twistEmbeddingOrder_lt_two_pow_385 :
    twistEmbeddingOrder < 2 ^ 385 := by
  have hpow : (2 : ℕ) ^ 385 = 4096 ^ 32 * 2 := by
    rw [show 385 = 12 * 32 + 1 by norm_num, pow_succ, pow_mul]
    norm_num
  rw [hpow]
  unfold twistEmbeddingOrder twistOrder p n
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem twist_embedding_pow_eq_one :
    (p : ZMod twistOrder) ^ twistEmbeddingOrder = 1 := by
  unfold twistEmbeddingOrder twistOrder p n
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem twist_embedding_pow_div_2 :
    (p : ZMod twistOrder) ^ (twistEmbeddingOrder / 2) ≠ 1 := by
  unfold twistEmbeddingOrder twistOrder p n
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem twist_embedding_pow_div_61 :
    (p : ZMod twistOrder) ^ (twistEmbeddingOrder / 61) ≠ 1 := by
  unfold twistEmbeddingOrder twistOrder p n
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem twist_embedding_pow_div_15083 :
    (p : ZMod twistOrder) ^ (twistEmbeddingOrder / 15083) ≠ 1 := by
  unfold twistEmbeddingOrder twistOrder p n
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem twist_embedding_pow_div_297191 :
    (p : ZMod twistOrder) ^ (twistEmbeddingOrder / 297191) ≠ 1 := by
  unfold twistEmbeddingOrder twistOrder p n
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem twist_embedding_pow_div_tq1 :
    (p : ZMod twistOrder) ^ (twistEmbeddingOrder / tq1) ≠ 1 := by
  unfold twistEmbeddingOrder twistOrder p n tq1
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem twist_embedding_pow_div_tq2 :
    (p : ZMod twistOrder) ^ (twistEmbeddingOrder / tq2) ≠ 1 := by
  unfold twistEmbeddingOrder twistOrder p n tq2
  decide

theorem twist_embedding_pow_div_prime_ne_one :
    ∀ q : ℕ, q.Prime → q ∣ twistEmbeddingOrder →
      (p : ZMod twistOrder) ^ (twistEmbeddingOrder / q) ≠ 1 := by
  intro q hq hdvd
  have hmem : q ∈ twistEmbeddingOrderFactors := by
    apply prime_mem_list_of_dvd_prod hq twistEmbeddingOrderFactors_prime
    rwa [twistEmbeddingOrderFactors_prod]
  simp only [twistEmbeddingOrderFactors, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact twist_embedding_pow_div_2
  · exact twist_embedding_pow_div_2
  · exact twist_embedding_pow_div_61
  · exact twist_embedding_pow_div_15083
  · exact twist_embedding_pow_div_297191
  · exact twist_embedding_pow_div_tq1
  · exact twist_embedding_pow_div_tq2

theorem orderOf_p_twist_eq :
    orderOf (p : ZMod twistOrder) = twistEmbeddingOrder :=
  orderOf_eq_of_pow_and_pow_div_prime
    twist_embedding_pow_eq_one twist_embedding_pow_div_prime_ne_one

noncomputable def p384TwistEmbeddingCertificate : EmbeddingDegreeCertificate p twistOrder where
  degree := twistEmbeddingOrder
  r_prime := twistOrder_prime
  degree_pos := lt_trans (pow_pos (by norm_num : 0 < 2) 384)
    two_pow_384_lt_twistEmbeddingOrder
  p_pow_eq_one := twist_embedding_pow_eq_one
  minimal := by
    intro k hk0 hkm hk
    have hdvd : twistEmbeddingOrder ∣ k := by
      rw [← orderOf_p_twist_eq, orderOf_dvd_iff_pow_eq_one]
      exact hk
    have hle : twistEmbeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) hkm

structure P384TwistEmbeddingProfile where
  twist_order_prime : Nat.Prime twistOrder
  embedding : EmbeddingDegreeCertificate p twistOrder
  degree_eq : embedding.degree = twistEmbeddingOrder
  factors_prime : ∀ q ∈ twistEmbeddingOrderFactors, Nat.Prime q
  factors_prod : twistEmbeddingOrderFactors.prod = twistEmbeddingOrder
  bit_bounds : 2 ^ 384 < twistEmbeddingOrder ∧ twistEmbeddingOrder < 2 ^ 385
  no_tiny_embedding : ∀ k, 0 < k → k < 2 ^ 384 → (p : ZMod twistOrder) ^ k ≠ 1

noncomputable def p384TwistEmbeddingProfile : P384TwistEmbeddingProfile where
  twist_order_prime := twistOrder_prime
  embedding := p384TwistEmbeddingCertificate
  degree_eq := rfl
  factors_prime := twistEmbeddingOrderFactors_prime
  factors_prod := twistEmbeddingOrderFactors_prod
  bit_bounds := ⟨two_pow_384_lt_twistEmbeddingOrder, twistEmbeddingOrder_lt_two_pow_385⟩
  no_tiny_embedding := by
    intro k hk0 hk h
    have hdvd : twistEmbeddingOrder ∣ k := by
      rw [← orderOf_p_twist_eq, orderOf_dvd_iff_pow_eq_one]
      exact h
    have hle : twistEmbeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) (lt_trans hk two_pow_384_lt_twistEmbeddingOrder)

theorem p384_twist_no_embedding_below_two_pow_384
    (k : ℕ) (hk0 : 0 < k) (hk : k < 2 ^ 384) :
    (p : ZMod twistOrder) ^ k ≠ 1 :=
  p384TwistEmbeddingProfile.no_tiny_embedding k hk0 hk

end P384TwistChecklist
