import Mathlib

/-!
# secp256k1 explicit embedding-degree checklist profile

Standalone Lean 4 + Mathlib instantiation of the generic checklist
embedding-degree certificate for secp256k1 arithmetic: prime p/n Lucas
certificates, exact embedding order `(n - 1) / 6` (~253 bits), its prime
factor list, modular power/prime-divisor checks, and no small embedding
degree below `2^253`.  Arithmetic profile only; no security claim.
-/

namespace Secp256k1EmbeddingChecklist

def p : ℕ := 2 ^ 256 - 2 ^ 32 - 977

def n : ℕ :=
  115792089237316195423570985008687907852837564279074904382605163141518161494337

theorem p_prime : Nat.Prime p := by
  rw [show p =
    115792089237316195423570985008687907853269984665640564039457584007908834671663
      by norm_num [p]]
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 7] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 13] },
    .lucas { root := 6, primeFactors := [2, 3, 22149492674086928081353] },
    .lucas { root := 5, primeFactors := [2, 3, 5323, 173378833005251801] },
    .lucas { root := 5, primeFactors := [2, 3, 887] },
    .lucas { root := 6, primeFactors := [2, 5, 2621, 24809, 13331831] },
    .lucas { root := 2, primeFactors := [2, 5, 131] },
    .lucas { root := 6, primeFactors := [2, 7, 443] },
    .lucas { root := 13, primeFactors := [2, 5, 971, 1373] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 3, primeFactors := [2, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001] },
    .lucas { root := 3, primeFactors := [2, 3, 271] },
    .lucas { root := 3, primeFactors := [2, 83] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 67] },
    .lucas { root := 3, primeFactors := [2, 5, 103] },
    .lucas { root := 2, primeFactors := [2, 101, 239] },
    .lucas { root := 3, primeFactors := [2, 3, 1206781] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 20113] },
    .lucas { root := 10, primeFactors := [2, 3, 419] },
    .lucas { root := 3, primeFactors := [2, 5, 7, 29, 53] },
  ])

theorem n_prime : Nat.Prime n := by
  rw [show n =
    115792089237316195423570985008687907852837564279074904382605163141518161494337
      by rfl]
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 149, 631, 107361793816595537, 174723607534414371449, 341948486974166000522343609283189] },
    .lucas { root := 3, primeFactors := [2, 16699, 85831, 4681609] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 23] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 2861] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 13] },
    .lucas { root := 23, primeFactors := [2, 3, 97, 2011] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 67] },
    .lucas { root := 3, primeFactors := [2, 17, 59, 4051, 120233, 44706919] },
    .lucas { root := 10, primeFactors := [2, 3, 5] },
    .lucas { root := 3, primeFactors := [2, 7, 19, 113] },
    .lucas { root := 6, primeFactors := [2, 3, 797, 9349] },
    .lucas { root := 2, primeFactors := [2, 3, 19, 41] },
    .lucas { root := 2, primeFactors := [2, 3, 109, 29047611873442575647497758179] },
    .lucas { root := 2, primeFactors := [2, 293, 305873, 545358713, 297159362677] },
    .lucas { root := 3, primeFactors := [2, 7, 2731] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] },
    .lucas { root := 5, primeFactors := [2, 41, 59, 28181] },
    .lucas { root := 2, primeFactors := [2, 5, 1409] },
    .lucas { root := 3, primeFactors := [2, 11] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 461, 1627771] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 29, 1871] },
    .lucas { root := 14, primeFactors := [2, 5, 11, 17] },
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

def embeddingOrder : ℕ := (n - 1) / 6

def embeddingOddFactors : List ℕ :=
  [149, 631, 107361793816595537, 174723607534414371449,
    341948486974166000522343609283189]

def embeddingPrimeFactors : List ℕ :=
  [2, 2, 2, 2, 2] ++ embeddingOddFactors

theorem embeddingOddFactors_prime : ∀ q ∈ embeddingOddFactors, q.Prime := by
  intro q hq
  simp only [embeddingOddFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 16699, 85831, 4681609] },
      .lucas { root := 3, primeFactors := [2, 3, 11, 23] },
      .lucas { root := 3, primeFactors := [2, 3, 5, 2861] },
      .lucas { root := 2, primeFactors := [2, 5, 11, 13] },
      .lucas { root := 23, primeFactors := [2, 3, 97, 2011] },
      .lucas { root := 3, primeFactors := [2, 3, 5, 67] },
    ])
  · primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 17, 59, 4051, 120233, 44706919] },
      .lucas { root := 10, primeFactors := [2, 3, 5] },
      .lucas { root := 3, primeFactors := [2, 7, 19, 113] },
      .lucas { root := 6, primeFactors := [2, 3, 797, 9349] },
      .lucas { root := 2, primeFactors := [2, 3, 19, 41] },
    ])
  · primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 109, 29047611873442575647497758179] },
      .lucas { root := 2, primeFactors := [2, 293, 305873, 545358713, 297159362677] },
      .lucas { root := 3, primeFactors := [2, 7, 2731] },
      .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] },
      .lucas { root := 5, primeFactors := [2, 41, 59, 28181] },
      .lucas { root := 2, primeFactors := [2, 5, 1409] },
      .lucas { root := 3, primeFactors := [2, 11] },
      .lucas { root := 2, primeFactors := [2, 3, 11, 461, 1627771] },
      .lucas { root := 3, primeFactors := [2, 3, 5, 29, 1871] },
      .lucas { root := 14, primeFactors := [2, 5, 11, 17] },
    ])

theorem embeddingPrimeFactors_prime :
    ∀ q ∈ embeddingPrimeFactors, q.Prime := by
  intro q hq
  unfold embeddingPrimeFactors at hq
  rw [List.mem_append] at hq
  rcases hq with h2 | hodd
  · have hq2 : q = 2 := by simpa using h2
    subst hq2
    norm_num
  · exact embeddingOddFactors_prime q hodd

def embeddingOddProduct : ℕ :=
  149 * 631 * 107361793816595537 * 174723607534414371449 *
    341948486974166000522343609283189

theorem embeddingOrder_eq : embeddingOrder = 2 ^ 5 * embeddingOddProduct := by
  rw [show embeddingOrder = (n - 1) / 6 by rfl]
  unfold n embeddingOddProduct
  norm_num

theorem embeddingOddProduct_eq : embeddingOddProduct = embeddingOddFactors.prod := by
  unfold embeddingOddProduct embeddingOddFactors
  norm_num [List.prod]

theorem embeddingOrderFactors_prod :
    embeddingPrimeFactors.prod = embeddingOrder := by
  unfold embeddingPrimeFactors
  rw [List.prod_append]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [← embeddingOddProduct_eq, embeddingOrder_eq]
  norm_num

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

theorem prime_mem_of_dvd_embeddingOrder {q : ℕ} (hq : q.Prime)
    (h : q ∣ embeddingOrder) : q ∈ embeddingPrimeFactors := by
  rw [embeddingOrder_eq, embeddingOddProduct_eq] at h
  rcases hq.dvd_mul.mp h with h2 | hp
  · have hq2 : q = 2 := by
      have hq_dvd_two : q ∣ 2 := hq.dvd_of_dvd_pow h2
      exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hq_dvd_two
    simp [embeddingPrimeFactors, hq2]
  · have hmem : q ∈ embeddingOddFactors :=
      prime_mem_list_of_dvd_prod hq embeddingOddFactors_prime hp
    simp [embeddingPrimeFactors, hmem]

set_option maxRecDepth 4096 in
theorem embedding_pow_eq_one : (p : ZMod n) ^ embeddingOrder = 1 := by
  decide

set_option maxRecDepth 4096 in
theorem embedding_pow_div_prime_checks :
    ∀ q ∈ embeddingPrimeFactors, (p : ZMod n) ^ (embeddingOrder / q) ≠ 1 := by
  decide

theorem embedding_pow_div_prime_ne_one :
    ∀ q : ℕ, q.Prime → q ∣ embeddingOrder →
      (p : ZMod n) ^ (embeddingOrder / q) ≠ 1 := by
  intro q hq hdvd
  exact embedding_pow_div_prime_checks q (prime_mem_of_dvd_embeddingOrder hq hdvd)

theorem orderOf_p_eq_embeddingOrder : orderOf (p : ZMod n) = embeddingOrder :=
  orderOf_eq_of_pow_and_pow_div_prime embedding_pow_eq_one embedding_pow_div_prime_ne_one

theorem two_pow_253_lt_embeddingOrder : 2 ^ 253 < embeddingOrder := by
  unfold embeddingOrder n
  norm_num

theorem embeddingOrder_lt_two_pow_254 : embeddingOrder < 2 ^ 254 := by
  unfold embeddingOrder n
  norm_num

noncomputable def secp256k1EmbeddingCertificate : EmbeddingDegreeCertificate p n where
  degree := embeddingOrder
  r_prime := n_prime
  degree_pos := lt_trans (pow_pos (by norm_num : 0 < 2) 253)
    two_pow_253_lt_embeddingOrder
  p_pow_eq_one := embedding_pow_eq_one
  minimal := by
    intro k hk0 hkm hk
    have hdvd : embeddingOrder ∣ k := by
      rw [← orderOf_p_eq_embeddingOrder, orderOf_dvd_iff_pow_eq_one]
      exact hk
    have hle : embeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) hkm

structure Secp256k1EmbeddingProfile where
  field_prime : Nat.Prime p
  subgroup_order_prime : Nat.Prime n
  embedding : EmbeddingDegreeCertificate p n
  degree_eq : embedding.degree = embeddingOrder
  factors_prime : ∀ q ∈ embeddingPrimeFactors, Nat.Prime q
  factors_prod : embeddingPrimeFactors.prod = embeddingOrder
  bit_bounds : 2 ^ 253 < embeddingOrder ∧ embeddingOrder < 2 ^ 254
  no_tiny_embedding : ∀ k, 0 < k → k < 2 ^ 253 → (p : ZMod n) ^ k ≠ 1

noncomputable def secp256k1EmbeddingProfile : Secp256k1EmbeddingProfile where
  field_prime := p_prime
  subgroup_order_prime := n_prime
  embedding := secp256k1EmbeddingCertificate
  degree_eq := rfl
  factors_prime := embeddingPrimeFactors_prime
  factors_prod := embeddingOrderFactors_prod
  bit_bounds := ⟨two_pow_253_lt_embeddingOrder, embeddingOrder_lt_two_pow_254⟩
  no_tiny_embedding := by
    intro k hk0 hk h
    have hdvd : embeddingOrder ∣ k := by
      rw [← orderOf_p_eq_embeddingOrder, orderOf_dvd_iff_pow_eq_one]
      exact h
    have hle : embeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) (lt_trans hk two_pow_253_lt_embeddingOrder)

end Secp256k1EmbeddingChecklist
