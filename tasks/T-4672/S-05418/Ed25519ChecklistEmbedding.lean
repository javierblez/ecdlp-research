import Mathlib

/-!
# Ed25519 explicit prime-subgroup embedding-degree checklist profile

Standalone Lean 4 + Mathlib certificate for the exact Ed25519 prime-subgroup
embedding degree `(l - 1) / 6` (250 bits), including Lucas primality
certificates for `p` and `l`, large factors `q1`, `q2`, the prime factor list,
power/prime-divisor checks, and the no-small-embedding bound below `2^249`.
This is an arithmetic comparison profile only, not an Ed25519 security proof.
-/

namespace Ed25519EmbeddingChecklist

def p : ℕ := 2 ^ 255 - 19

def l : ℕ := 2 ^ 252 + 27742317777372353535851937790883648493

theorem p_prime : Nat.Prime p := by
  rw [show p =
    57896044618658097711785492504343953926634992332820282019728792003956564819949
      by norm_num [p]]
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 65147, 74058212732561358302231226437062788676166966415465897661863160754340907] },
    .lucas { root := 2, primeFactors := [2, 32573] },
    .lucas { root := 2, primeFactors := [2, 17, 479] },
    .lucas { root := 2, primeFactors := [2, 3, 353, 57467, 132049, 1923133, 31757755568855353, 75445702479781427272750846543864801] },
    .lucas { root := 2, primeFactors := [2, 59, 487] },
    .lucas { root := 26, primeFactors := [2, 3, 7, 131] },
    .lucas { root := 2, primeFactors := [2, 3, 43, 3727] },
    .lucas { root := 3, primeFactors := [2, 3, 23] },
    .lucas { root := 10, primeFactors := [2, 3, 31, 107, 223, 4153, 430751] },
    .lucas { root := 5, primeFactors := [2, 3, 173] },
    .lucas { root := 17, primeFactors := [2, 5, 1723] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 41] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 75707, 72106336199, 1919519569386763] },
    .lucas { root := 2, primeFactors := [2, 37853] },
    .lucas { root := 2, primeFactors := [2, 9463] },
    .lucas { root := 3, primeFactors := [2, 3, 19, 83] },
    .lucas { root := 7, primeFactors := [2, 13, 2773320623] },
    .lucas { root := 5, primeFactors := [2, 2437, 569003] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 29] },
    .lucas { root := 2, primeFactors := [2, 7, 97, 419] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 19, 47, 127, 8574133] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 103, 991] },
  ])

theorem l_prime : Nat.Prime l := by
  rw [show l =
    7237005577332262213973186563042994240857116359379907606001950938285454250989
      by norm_num [l]]
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 11, 198211423230930754013084525763697, 276602624281642239937218680557139826668747] },
    .lucas { root := 5, primeFactors := [2, 3, 23, 58964693, 3044861653679985063343] },
    .lucas { root := 2, primeFactors := [2, 14741173] },
    .lucas { root := 2, primeFactors := [2, 3, 409477] },
    .lucas { root := 2, primeFactors := [2, 3, 34123] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 47] },
    .lucas { root := 5, primeFactors := [2, 3, 11, 30703, 82163, 137849, 132667] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 17, 43] },
    .lucas { root := 2, primeFactors := [2, 41081] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 47] },
    .lucas { root := 3, primeFactors := [2, 5, 13, 79] },
    .lucas { root := 3, primeFactors := [2, 17231] },
    .lucas { root := 13, primeFactors := [2, 5, 1723] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 41] },
    .lucas { root := 5, primeFactors := [2, 3, 22111] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 11, 67] },
    .lucas { root := 2, primeFactors := [2, 7, 19757330305831588566944191468367130476339] },
    .lucas { root := 2, primeFactors := [2, 269, 213441916511, 172054593956031949258510691] },
    .lucas { root := 13, primeFactors := [2, 5, 73, 292386187] },
    .lucas { root := 2, primeFactors := [2, 3, 307, 5879] },
    .lucas { root := 11, primeFactors := [2, 2939] },
    .lucas { root := 2, primeFactors := [2, 13, 113] },
    .lucas { root := 2, primeFactors := [2, 5, 1361, 2851, 4434155615661930479] },
    .lucas { root := 3, primeFactors := [2, 5, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 19] },
    .lucas { root := 17, primeFactors := [2, 41, 43, 1257559732178653] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 23, 1224481, 531581] },
    .lucas { root := 13, primeFactors := [2, 3, 5, 2551] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 17] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 3797] },
    .lucas { root := 2, primeFactors := [2, 13, 73] },
  ])

def q1 : ℕ := 198211423230930754013084525763697

def q2 : ℕ := 276602624281642239937218680557139826668747

def lMinusOneWitnesses : Mathlib.Tactic.Primality.CertMode := .witnesses [
  .lucas { root := 2, primeFactors := [2, 3, 11, q1, q2] },
  .lucas { root := 5, primeFactors := [2, 3, 23, 58964693, 3044861653679985063343] },
  .lucas { root := 2, primeFactors := [2, 14741173] },
  .lucas { root := 2, primeFactors := [2, 3, 409477] },
  .lucas { root := 2, primeFactors := [2, 3, 34123] },
  .lucas { root := 2, primeFactors := [2, 3, 11, 47] },
  .lucas { root := 5, primeFactors := [2, 3, 11, 30703, 82163, 137849, 132667] },
  .lucas { root := 3, primeFactors := [2, 3, 7, 17, 43] },
  .lucas { root := 2, primeFactors := [2, 41081] },
  .lucas { root := 3, primeFactors := [2, 5, 13, 79] },
  .lucas { root := 3, primeFactors := [2, 17231] },
  .lucas { root := 13, primeFactors := [2, 5, 1723] },
  .lucas { root := 3, primeFactors := [2, 3, 7, 41] },
  .lucas { root := 5, primeFactors := [2, 3, 22111] },
  .lucas { root := 6, primeFactors := [2, 3, 5, 11, 67] },
  .lucas { root := 2, primeFactors := [2, 7, 19757330305831588566944191468367130476339] },
  .lucas { root := 2, primeFactors := [2, 269, 213441916511, 172054593956031949258510691] },
  .lucas { root := 13, primeFactors := [2, 5, 73, 292386187] },
  .lucas { root := 2, primeFactors := [2, 3, 307, 5879] },
  .lucas { root := 11, primeFactors := [2, 2939] },
  .lucas { root := 2, primeFactors := [2, 13, 113] },
  .lucas { root := 2, primeFactors := [2, 5, 1361, 2851, 4434155615661930479] },
  .lucas { root := 3, primeFactors := [2, 5, 17] },
  .lucas { root := 2, primeFactors := [2, 3, 5, 19] },
  .lucas { root := 17, primeFactors := [2, 41, 43, 1257559732178653] },
  .lucas { root := 2, primeFactors := [2, 3, 7, 23, 1224481, 531581] },
  .lucas { root := 13, primeFactors := [2, 3, 5, 2551] },
  .lucas { root := 6, primeFactors := [2, 3, 5, 17] },
  .lucas { root := 2, primeFactors := [2, 5, 7, 3797] },
  .lucas { root := 2, primeFactors := [2, 13, 73] },
]

theorem q1_prime : Nat.Prime q1 := by
  unfold q1
  primality (cert := lMinusOneWitnesses)

theorem q2_prime : Nat.Prime q2 := by
  unfold q2
  primality (cert := lMinusOneWitnesses)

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

def embeddingOrder : ℕ := (l - 1) / 6

def embeddingOrderFactors : List ℕ := [2, 11, q1, q2]

theorem l_minus_one_factors :
    l - 1 = 2 ^ 2 * 3 * 11 * q1 * q2 := by
  unfold l q1 q2
  decide

theorem embeddingOrder_factors :
    embeddingOrder = 2 * 11 * q1 * q2 := by
  unfold embeddingOrder l q1 q2
  decide

theorem embeddingOrderFactors_prod :
    embeddingOrderFactors.prod = embeddingOrder := by
  rw [embeddingOrder_factors]
  unfold embeddingOrderFactors
  simp
  ring

theorem embeddingOrderFactors_prime :
    ∀ q ∈ embeddingOrderFactors, Nat.Prime q := by
  intro q hq
  simp only [embeddingOrderFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact q1_prime
  · exact q2_prime

theorem prime_mem_list_of_dvd_prod {q : ℕ} (hq : q.Prime) {lst : List ℕ}
    (hl : ∀ p ∈ lst, p.Prime) (h : q ∣ lst.prod) : q ∈ lst := by
  induction lst with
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

theorem two_pow_249_lt_embeddingOrder : 2 ^ 249 < embeddingOrder := by
  have hpow : (2 : ℕ) ^ 249 = 8 ^ 83 := by
    rw [show 249 = 3 * 83 by norm_num, pow_mul]
    norm_num
  rw [hpow]
  unfold embeddingOrder l
  norm_num

theorem embeddingOrder_lt_two_pow_250 : embeddingOrder < 2 ^ 250 := by
  have hpow : (2 : ℕ) ^ 250 = 8 ^ 83 * 2 := by
    rw [show 250 = 3 * 83 + 1 by norm_num, pow_succ, pow_mul]
    norm_num
  rw [hpow]
  unfold embeddingOrder l
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_eq_one : (p : ZMod l) ^ embeddingOrder = 1 := by
  unfold embeddingOrder p l
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_2 : (p : ZMod l) ^ (embeddingOrder / 2) ≠ 1 := by
  unfold embeddingOrder p l
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_11 : (p : ZMod l) ^ (embeddingOrder / 11) ≠ 1 := by
  unfold embeddingOrder p l
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_q1 : (p : ZMod l) ^ (embeddingOrder / q1) ≠ 1 := by
  unfold embeddingOrder p l q1
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_q2 : (p : ZMod l) ^ (embeddingOrder / q2) ≠ 1 := by
  unfold embeddingOrder p l q2
  decide

theorem embedding_pow_div_prime_ne_one :
    ∀ q : ℕ, q.Prime → q ∣ embeddingOrder →
      (p : ZMod l) ^ (embeddingOrder / q) ≠ 1 := by
  intro q hq hdvd
  have hmem : q ∈ embeddingOrderFactors := by
    apply prime_mem_list_of_dvd_prod hq embeddingOrderFactors_prime
    rwa [embeddingOrderFactors_prod]
  simp only [embeddingOrderFactors, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact embedding_pow_div_2
  · exact embedding_pow_div_11
  · exact embedding_pow_div_q1
  · exact embedding_pow_div_q2

theorem orderOf_p_eq_embeddingOrder : orderOf (p : ZMod l) = embeddingOrder :=
  orderOf_eq_of_pow_and_pow_div_prime embedding_pow_eq_one embedding_pow_div_prime_ne_one

noncomputable def ed25519EmbeddingCertificate : EmbeddingDegreeCertificate p l where
  degree := embeddingOrder
  r_prime := l_prime
  degree_pos := lt_trans (pow_pos (by norm_num : 0 < 2) 249)
    two_pow_249_lt_embeddingOrder
  p_pow_eq_one := embedding_pow_eq_one
  minimal := by
    intro k hk0 hkm hk
    have hdvd : embeddingOrder ∣ k := by
      rw [← orderOf_p_eq_embeddingOrder, orderOf_dvd_iff_pow_eq_one]
      exact hk
    have hle : embeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) hkm

structure Ed25519EmbeddingProfile where
  field_prime : Nat.Prime p
  subgroup_order_prime : Nat.Prime l
  embedding : EmbeddingDegreeCertificate p l
  degree_eq : embedding.degree = embeddingOrder
  factors_prime : ∀ q ∈ embeddingOrderFactors, Nat.Prime q
  factors_prod : embeddingOrderFactors.prod = embeddingOrder
  bit_bounds : 2 ^ 249 < embeddingOrder ∧ embeddingOrder < 2 ^ 250
  no_tiny_embedding : ∀ k, 0 < k → k < 2 ^ 249 → (p : ZMod l) ^ k ≠ 1

noncomputable def ed25519EmbeddingProfile : Ed25519EmbeddingProfile where
  field_prime := p_prime
  subgroup_order_prime := l_prime
  embedding := ed25519EmbeddingCertificate
  degree_eq := rfl
  factors_prime := embeddingOrderFactors_prime
  factors_prod := embeddingOrderFactors_prod
  bit_bounds := ⟨two_pow_249_lt_embeddingOrder, embeddingOrder_lt_two_pow_250⟩
  no_tiny_embedding := by
    intro k hk0 hk h
    have hdvd : embeddingOrder ∣ k := by
      rw [← orderOf_p_eq_embeddingOrder, orderOf_dvd_iff_pow_eq_one]
      exact h
    have hle : embeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) (lt_trans hk two_pow_249_lt_embeddingOrder)

end Ed25519EmbeddingChecklist
