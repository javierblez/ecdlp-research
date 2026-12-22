import Mathlib

/-!
# P-384 explicit embedding-degree checklist profile

Standalone Lean 4 + Mathlib instantiation of the generic checklist
`EmbeddingDegreeCertificate` for NIST P-384.  It records p, n, their Lucas
primality certificates, the exact embedding order `(n - 1) / 14`, its prime
factor list with Pratt/Lucas witnesses for the two large factors, all
prime-divisor power checks, and the no-small-embedding consequence below
`2^380`.  This is a comparison arithmetic/embedding checklist profile only,
not a point-count or security proof.
-/

namespace P384Checklist

def p : ℕ :=
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319

def n : ℕ :=
  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643

theorem p_prime : Nat.Prime p := by
  unfold p
  primality (cert := .witnesses [
.lucas { root := 19, primeFactors := [2, 19, 67, 807145746439, 19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097] },
.lucas { root := 3, primeFactors := [2, 11, 8389, 38557, 312289, 1357291859799823621, 529709925838459440593, 12397338596863679689524759770405177749801411] },
.lucas { root := 2, primeFactors := [2, 3, 5, 413244619895455989650825325680172591660047] },
.lucas { root := 5, primeFactors := [2, 17, 97, 6051631, 20705423504133292078628634597817] },
.lucas { root := 5, primeFactors := [2, 3, 862725979338887169942859774909] },
.lucas { root := 2, primeFactors := [2, 3, 23964610537191310276190549303] },
.lucas { root := 5, primeFactors := [2, 336757, 35581458644053887931343] },
.lucas { root := 5, primeFactors := [2, 17, 41, 568151, 44925942675193] },
.lucas { root := 3, primeFactors := [2, 7, 181, 105957871, 246608641] },
.lucas { root := 2, primeFactors := [2, 3, 5, 67, 6317, 53448597593] },
.lucas { root := 5, primeFactors := [2, 3, 3517, 532247449] },
.lucas { root := 3, primeFactors := [2, 3, 47, 2862218959] },
.lucas { root := 3, primeFactors := [2, 13, 513928823] },
.lucas { root := 3, primeFactors := [2, 3, 157, 1373, 2213] },
.lucas { root := 7, primeFactors := [2, 3, 61, 363557] },
.lucas { root := 5, primeFactors := [2, 11, 59, 599, 661] },
.lucas { root := 19, primeFactors := [2, 3, 5, 21407] },
.lucas { root := 3, primeFactors := [2, 3, 5, 19, 211, 881] },
.lucas { root := 6, primeFactors := [2, 3, 5, 13, 59, 263] },
.lucas { root := 17, primeFactors := [2, 5, 11, 1033] },
.lucas { root := 2, primeFactors := [2, 97, 937] },
.lucas { root := 2, primeFactors := [2, 3, 7, 19, 211] },
.lucas { root := 14, primeFactors := [2, 3, 3253] },
.lucas { root := 2, primeFactors := [2, 3, 7, 17] },
.lucas { root := 5, primeFactors := [2, 7, 11, 139] },
.lucas { root := 6, primeFactors := [2, 3, 233] },
.lucas { root := 2, primeFactors := [2, 1579] },
.lucas { root := 2, primeFactors := [2, 3, 293] },
.lucas { root := 2, primeFactors := [2, 3, 271] },
.lucas { root := 2, primeFactors := [2, 7, 79] },
.lucas { root := 3, primeFactors := [2, 3, 263] },
.lucas { root := 2, primeFactors := [2, 7] },
.lucas { root := 5, primeFactors := [2, 3, 43] },
  ])

theorem n_prime : Nat.Prime n := by
  unfold n
  primality (cert := .witnesses [
.lucas { root := 2, primeFactors := [2, 3, 7, 13, 1124679999981664229965379347, 3055465788140352002733946906144561090641249606160407884365391979704929268480326390471] },
.lucas { root := 12, primeFactors := [2, 3, 5, 151, 347, 1276987, 1436833069313, 1059392654943455286185473617842338478315215895509773412096307] },
.lucas { root := 2, primeFactors := [2, 251, 248431, 8463023, 55942463741690639, 17942392077136950785977011829] },
.lucas { root := 6, primeFactors := [2, 3, 1495199339761412565498084319] },
.lucas { root := 6, primeFactors := [2, 3, 64901, 426632512014427833817] },
.lucas { root := 2, primeFactors := [2, 3, 1553, 120699720968197491947347] },
.lucas { root := 3, primeFactors := [2, 3, 13, 34429, 154950581, 290064143] },
.lucas { root := 11, primeFactors := [2, 3, 13, 89, 659, 23314383343543] },
.lucas { root := 7, primeFactors := [2, 7, 107, 37344768852931] },
.lucas { root := 3, primeFactors := [2, 3, 5, 7, 11, 149, 9863677] },
.lucas { root := 3, primeFactors := [2, 3, 17, 228572385721] },
.lucas { root := 3, primeFactors := [2, 16979, 330563] },
.lucas { root := 23, primeFactors := [2, 3, 5, 7, 272109983] },
.lucas { root := 5, primeFactors := [2, 79, 491, 3739] },
.lucas { root := 5, primeFactors := [2, 19, 73, 233, 421] },
.lucas { root := 2, primeFactors := [2, 5, 17, 455737] },
.lucas { root := 5, primeFactors := [2, 3, 311, 881] },
.lucas { root := 5, primeFactors := [2, 113, 37447] },
.lucas { root := 2, primeFactors := [2, 3, 29, 41, 179] },
.lucas { root := 11, primeFactors := [2, 3, 17, 1117] },
.lucas { root := 2, primeFactors := [2, 19, 8699] },
.lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] },
.lucas { root := 2, primeFactors := [2, 5, 11, 59] },
.lucas { root := 3, primeFactors := [2, 3, 79] },
.lucas { root := 2, primeFactors := [2, 3, 19, 151] },
.lucas { root := 2, primeFactors := [2, 13, 653] },
.lucas { root := 2, primeFactors := [2, 4349] },
.lucas { root := 2, primeFactors := [2, 1087] },
.lucas { root := 7, primeFactors := [2, 3, 7, 89] },
.lucas { root := 3, primeFactors := [2, 97] },
.lucas { root := 2, primeFactors := [2, 3, 31] },
.lucas { root := 3, primeFactors := [2, 3, 181] },
  ])

/-- Generic exact minimal embedding-degree certificate. -/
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

def q1 : ℕ := 1124679999981664229965379347

def q2 : ℕ :=
  3055465788140352002733946906144561090641249606160407884365391979704929268480326390471

def nMinusOneWitnesses : Mathlib.Tactic.Primality.CertMode := .witnesses [
  .lucas { root := 2, primeFactors := [2, 3, 7, 13, q1, q2] },
  .lucas { root := 12, primeFactors := [2, 3, 5, 151, 347, 1276987, 1436833069313, 1059392654943455286185473617842338478315215895509773412096307] },
  .lucas { root := 2, primeFactors := [2, 251, 248431, 8463023, 55942463741690639, 17942392077136950785977011829] },
  .lucas { root := 6, primeFactors := [2, 3, 1495199339761412565498084319] },
  .lucas { root := 6, primeFactors := [2, 3, 64901, 426632512014427833817] },
  .lucas { root := 2, primeFactors := [2, 3, 1553, 120699720968197491947347] },
  .lucas { root := 3, primeFactors := [2, 3, 13, 34429, 154950581, 290064143] },
  .lucas { root := 11, primeFactors := [2, 3, 13, 89, 659, 23314383343543] },
  .lucas { root := 7, primeFactors := [2, 7, 107, 37344768852931] },
  .lucas { root := 3, primeFactors := [2, 3, 5, 7, 11, 149, 9863677] },
  .lucas { root := 3, primeFactors := [2, 3, 17, 228572385721] },
  .lucas { root := 3, primeFactors := [2, 16979, 330563] },
  .lucas { root := 23, primeFactors := [2, 3, 5, 7, 272109983] },
  .lucas { root := 5, primeFactors := [2, 79, 491, 3739] },
  .lucas { root := 5, primeFactors := [2, 19, 73, 233, 421] },
  .lucas { root := 2, primeFactors := [2, 5, 17, 455737] },
  .lucas { root := 5, primeFactors := [2, 3, 311, 881] },
  .lucas { root := 5, primeFactors := [2, 113, 37447] },
  .lucas { root := 2, primeFactors := [2, 3, 29, 41, 179] },
  .lucas { root := 11, primeFactors := [2, 3, 17, 1117] },
  .lucas { root := 2, primeFactors := [2, 19, 8699] },
  .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] },
  .lucas { root := 2, primeFactors := [2, 5, 11, 59] },
  .lucas { root := 3, primeFactors := [2, 3, 79] },
  .lucas { root := 2, primeFactors := [2, 3, 19, 151] },
  .lucas { root := 2, primeFactors := [2, 13, 653] },
  .lucas { root := 2, primeFactors := [2, 4349] },
  .lucas { root := 2, primeFactors := [2, 1087] },
  .lucas { root := 7, primeFactors := [2, 3, 7, 89] },
  .lucas { root := 3, primeFactors := [2, 97] },
  .lucas { root := 2, primeFactors := [2, 3, 31] },
  .lucas { root := 3, primeFactors := [2, 3, 181] },
]

theorem q1_prime : Nat.Prime q1 := by
  unfold q1
  primality (cert := nMinusOneWitnesses)

theorem q2_prime : Nat.Prime q2 := by
  unfold q2
  primality (cert := nMinusOneWitnesses)

def embeddingOrder : ℕ := (n - 1) / 14

def embeddingOrderFactors : List ℕ := [3, 3, 7, 13, q1, q2]

theorem n_minus_one_factors :
    n - 1 = 2 * 3 ^ 2 * 7 ^ 2 * 13 * q1 * q2 := by
  unfold n q1 q2
  decide

theorem embeddingOrder_factors :
    embeddingOrder = 3 ^ 2 * 7 * 13 * q1 * q2 := by
  unfold embeddingOrder n q1 q2
  decide

theorem embeddingOrder_factors_prod :
    embeddingOrderFactors.prod = embeddingOrder := by
  rw [embeddingOrder_factors]
  unfold embeddingOrderFactors
  simp [pow_two]
  ring

theorem embeddingOrderFactors_prime :
    ∀ q ∈ embeddingOrderFactors, Nat.Prime q := by
  intro q hq
  simp only [embeddingOrderFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact q1_prime
  · exact q2_prime

theorem prime_mem_list_of_dvd_prod {q : ℕ} (hq : q.Prime) {l : List ℕ}
    (hl : ∀ p ∈ l, p.Prime) (h : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil =>
      simp at h
      subst h
      exfalso
      exact hq.ne_one rfl
  | cons a t ih =>
      rw [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with h | h
      · have hqa : q = a := (Nat.prime_dvd_prime_iff_eq hq (hl a (by simp))).mp h
        simp [hqa]
      · exact List.mem_cons_of_mem _ (ih (fun p hp => hl p (by simp [hp])) h)

theorem embeddingOrder_pos : 0 < embeddingOrder := by
  unfold embeddingOrder n
  decide

theorem two_pow_380_lt_embeddingOrder : 2 ^ 380 < embeddingOrder := by
  have hpow : (2 : ℕ) ^ 380 = 1024 ^ 38 := by
    rw [show 380 = 10 * 38 by norm_num, pow_mul]
    norm_num
  rw [hpow]
  unfold embeddingOrder n
  norm_num

theorem embeddingOrder_lt_two_pow_381 : embeddingOrder < 2 ^ 381 := by
  have hpow : (2 : ℕ) ^ 381 = 1024 ^ 38 * 2 := by
    rw [show 381 = 10 * 38 + 1 by norm_num, pow_succ, pow_mul]
    norm_num
  rw [hpow]
  unfold embeddingOrder n
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_eq_one : (p : ZMod n) ^ embeddingOrder = 1 := by
  unfold embeddingOrder p n
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_3 : (p : ZMod n) ^ (embeddingOrder / 3) ≠ 1 := by
  unfold embeddingOrder p n
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_7 : (p : ZMod n) ^ (embeddingOrder / 7) ≠ 1 := by
  unfold embeddingOrder p n
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_13 : (p : ZMod n) ^ (embeddingOrder / 13) ≠ 1 := by
  unfold embeddingOrder p n
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_q1 : (p : ZMod n) ^ (embeddingOrder / q1) ≠ 1 := by
  unfold embeddingOrder p n q1
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_q2 : (p : ZMod n) ^ (embeddingOrder / q2) ≠ 1 := by
  unfold embeddingOrder p n q2
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem embedding_pow_div_prime_checks :
    ∀ q ∈ embeddingOrderFactors,
      (p : ZMod n) ^ (embeddingOrder / q) ≠ 1 := by
  intro q hq
  simp only [embeddingOrderFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact embedding_pow_div_3
  · exact embedding_pow_div_3
  · exact embedding_pow_div_7
  · exact embedding_pow_div_13
  · exact embedding_pow_div_q1
  · exact embedding_pow_div_q2

theorem embedding_pow_div_prime_ne_one :
    ∀ q : ℕ, q.Prime → q ∣ embeddingOrder →
      (p : ZMod n) ^ (embeddingOrder / q) ≠ 1 := by
  intro q hq hdvd
  have hmem : q ∈ embeddingOrderFactors := by
    apply prime_mem_list_of_dvd_prod hq embeddingOrderFactors_prime
    rwa [embeddingOrder_factors_prod]
  exact embedding_pow_div_prime_checks q hmem

theorem orderOf_p_eq_embeddingOrder : orderOf (p : ZMod n) = embeddingOrder :=
  orderOf_eq_of_pow_and_pow_div_prime embedding_pow_eq_one embedding_pow_div_prime_ne_one

noncomputable def p384EmbeddingCertificate : EmbeddingDegreeCertificate p n where
  degree := embeddingOrder
  r_prime := n_prime
  degree_pos := embeddingOrder_pos
  p_pow_eq_one := embedding_pow_eq_one
  minimal := by
    intro k hk0 hkm hk
    have hdvd : embeddingOrder ∣ k := by
      rw [← orderOf_p_eq_embeddingOrder, orderOf_dvd_iff_pow_eq_one]
      exact hk
    have hle : embeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) hkm

structure P384EmbeddingProfile where
  field_prime : Nat.Prime p
  subgroup_order_prime : Nat.Prime n
  embedding : EmbeddingDegreeCertificate p n
  degree_eq_embeddingOrder : embedding.degree = embeddingOrder
  embeddingOrder_dvd : embeddingOrder ∣ n - 1
  factors_prime : ∀ q ∈ embeddingOrderFactors, Nat.Prime q
  factors_prod : embeddingOrderFactors.prod = embeddingOrder
  bit_bounds : 2 ^ 380 < embeddingOrder ∧ embeddingOrder < 2 ^ 381
  no_tiny_embedding : ∀ k, 0 < k → k < 2 ^ 380 → (p : ZMod n) ^ k ≠ 1

noncomputable def p384EmbeddingProfile : P384EmbeddingProfile where
  field_prime := p_prime
  subgroup_order_prime := n_prime
  embedding := p384EmbeddingCertificate
  degree_eq_embeddingOrder := rfl
  embeddingOrder_dvd := by
    unfold embeddingOrder
    exact Nat.div_dvd_of_dvd (by
      unfold n
      norm_num [Nat.dvd_iff_mod_eq_zero])
  factors_prime := embeddingOrderFactors_prime
  factors_prod := embeddingOrder_factors_prod
  bit_bounds := ⟨two_pow_380_lt_embeddingOrder, embeddingOrder_lt_two_pow_381⟩
  no_tiny_embedding := by
    intro k hk0 hk h
    have hdvd : embeddingOrder ∣ k := by
      rw [← orderOf_p_eq_embeddingOrder, orderOf_dvd_iff_pow_eq_one]
      exact h
    have hle : embeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) (lt_trans hk two_pow_380_lt_embeddingOrder)

theorem p384_embeddingDegree_eq :
    orderOf (p : ZMod n) = embeddingOrder :=
  orderOf_p_eq_embeddingOrder

theorem p384_no_embedding_below_two_pow_380 (k : ℕ) (hk0 : 0 < k) (hk : k < 2 ^ 380) :
    (p : ZMod n) ^ k ≠ 1 :=
  p384EmbeddingProfile.no_tiny_embedding k hk0 hk

end P384Checklist
