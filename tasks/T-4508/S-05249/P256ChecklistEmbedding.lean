import Mathlib

/-!
# P-256 explicit embedding-degree checklist profile

Standalone Lean 4 + Mathlib instantiation of the generic checklist
`EmbeddingDegreeCertificate` for NIST P-256.  It records the P-256 field prime
`p`, prime subgroup order `n`, their Lucas primality certificates, the exact
255-bit multiplicative embedding order `embeddingOrder = ord_n(p)`, the prime
factorization of that order, and the soundness consequences (minimality,
power divisibility, and no small embedding degree below `2^254`).

This is an arithmetic/embedding checklist profile only; no point-count or
security claim is made here.
-/

namespace P256Checklist

/-- The P-256 base-field prime. -/
def p : ℕ := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

/-- The P-256 prime subgroup order. -/
def n : ℕ := 115792089210356248762697446949407573529996955224135760342422259061068512044369

theorem p_prime : Nat.Prime p := by
  rw [show p = 115792089210356248762697446949407573530086143415290314195533631308867097853951 by norm_num [p]]
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 5, 17, 257, 641, 1531, 65537, 490463, 6700417, 835945042244614951780389953367877943453916927241] },
    .lucas { root := 7, primeFactors := [2, 3, 71, 131, 373, 3407, 17449, 38189, 187019741, 622491383, 1002328039319, 2624747550333869278416773953] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 774023187263532362759620327192479577272145303] },
    .lucas { root := 3, primeFactors := [2, 3, 2411, 34282281433, 11290956913871, 46076956964474543] },
    .lucas { root := 7, primeFactors := [2, 3, 1297, 16879, 208150935158385979] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 43, 127, 3023, 191039911] },
    .lucas { root := 5, primeFactors := [2, 23, 18169, 78283, 704251] },
    .lucas { root := 13, primeFactors := [2, 5, 17, 66417393611] },
    .lucas { root := 19, primeFactors := [2, 126241, 3969899] },
    .lucas { root := 6, primeFactors := [2, 5, 53, 173, 197, 3677] },
    .lucas { root := 17, primeFactors := [2, 3, 7, 204061199] },
    .lucas { root := 5, primeFactors := [2, 311245691] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 17, 29, 311] },
    .lucas { root := 11, primeFactors := [2, 11, 23, 107, 3769] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 41, 155317] },
    .lucas { root := 2, primeFactors := [2, 5, 9350987] },
    .lucas { root := 2, primeFactors := [2, 17, 229, 1201] },
    .lucas { root := 5, primeFactors := [2, 3, 17449] },
    .lucas { root := 2, primeFactors := [2, 19, 104471] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 313] },
    .lucas { root := 14, primeFactors := [2, 7, 53, 661] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 43] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 263] },
    .lucas { root := 11, primeFactors := [2, 5, 31, 337] },
    .lucas { root := 3, primeFactors := [2, 3, 4349] },
    .lucas { root := 3, primeFactors := [2] },
    .lucas { root := 2, primeFactors := [2, 9547] },
    .lucas { root := 11, primeFactors := [2, 3, 757] },
    .lucas { root := 14, primeFactors := [2, 3, 727] },
    .lucas { root := 3, primeFactors := [2, 3, 29, 97] },
    .lucas { root := 2, primeFactors := [2, 3, 37, 43] },
    .lucas { root := 2, primeFactors := [2, 1087] },
    .lucas { root := 7, primeFactors := [2, 3, 157] },
    .lucas { root := 2, primeFactors := [2, 919] },
    .lucas { root := 5, primeFactors := [2, 13, 131] },
    .lucas { root := 5, primeFactors := [2, 1511] },
    .lucas { root := 6, primeFactors := [2, 5, 241] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 17] },
    .lucas { root := 11, primeFactors := [2, 5, 151] },
    .lucas { root := 10, primeFactors := [2, 3] },
    .lucas { root := 11, primeFactors := [2, 3, 5] },
    .lucas { root := 3, primeFactors := [2, 3, 181] },
    .lucas { root := 7, primeFactors := [2, 3, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 7] },
    .lucas { root := 5, primeFactors := [2, 3, 11] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 11] },
    .lucas { root := 3, primeFactors := [2, 5] },
    .lucas { root := 2, primeFactors := [2, 3, 31] },
    .lucas { root := 10, primeFactors := [2, 3, 7] },
    .lucas { root := 10, primeFactors := [2, 3, 13] },
    .lucas { root := 17, primeFactors := [2, 5, 31] },
    .lucas { root := 5, primeFactors := [2, 131] },
    .lucas { root := 3, primeFactors := [2] },
    .lucas { root := 7, primeFactors := [2, 3, 5] },
    .lucas { root := 6, primeFactors := [2, 3, 19] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 2, primeFactors := [2, 3, 5] },
    .lucas { root := 2, primeFactors := [2, 43] },
    .lucas { root := 5, primeFactors := [2, 3, 13] },
    .lucas { root := 6, primeFactors := [2, 3, 5] },
    .lucas { root := 2, primeFactors := [2, 5, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 7] },
    .lucas { root := 2, primeFactors := [2, 53] },
    .lucas { root := 5, primeFactors := [2, 3] },
    .lucas { root := 7, primeFactors := [2, 5, 7] },
    .lucas { root := 2, primeFactors := [2, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 7] },
    .lucas { root := 6, primeFactors := [2, 5] },
    .lucas { root := 2, primeFactors := [2, 3] },
    .lucas { root := 3, primeFactors := [2, 3, 5] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 5, primeFactors := [2, 11] },
    .lucas { root := 2, primeFactors := [2, 3] },
    .lucas { root := 3, primeFactors := [2] },
    .lucas { root := 2, primeFactors := [2, 3] },
    .lucas { root := 2, primeFactors := [2, 5] },
    .lucas { root := 3, primeFactors := [2, 3] },
    .lucas { root := 2, primeFactors := [2] },
    .lucas { root := 2, primeFactors := [2] },
    .lucas { root := 3, primeFactors := [] },
  ])

theorem n_prime : Nat.Prime n := by
  rw [show n = 115792089210356248762697446949407573529996955224135760342422259061068512044369 by rfl]
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 5, 17, 257, 641, 1531, 65537, 490463, 6700417, 835945042244614951780389953367877943453916927241] },
    .lucas { root := 7, primeFactors := [2, 3, 71, 131, 373, 3407, 17449, 38189, 187019741, 622491383, 1002328039319, 2624747550333869278416773953] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 774023187263532362759620327192479577272145303] },
    .lucas { root := 3, primeFactors := [2, 3, 2411, 34282281433, 11290956913871, 46076956964474543] },
    .lucas { root := 7, primeFactors := [2, 3, 1297, 16879, 208150935158385979] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 43, 127, 3023, 191039911] },
    .lucas { root := 5, primeFactors := [2, 23, 18169, 78283, 704251] },
    .lucas { root := 13, primeFactors := [2, 5, 17, 66417393611] },
    .lucas { root := 19, primeFactors := [2, 126241, 3969899] },
    .lucas { root := 6, primeFactors := [2, 5, 53, 173, 197, 3677] },
    .lucas { root := 17, primeFactors := [2, 3, 7, 204061199] },
    .lucas { root := 5, primeFactors := [2, 311245691] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 17, 29, 311] },
    .lucas { root := 11, primeFactors := [2, 11, 23, 107, 3769] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 41, 155317] },
    .lucas { root := 2, primeFactors := [2, 5, 9350987] },
    .lucas { root := 2, primeFactors := [2, 17, 229, 1201] },
    .lucas { root := 5, primeFactors := [2, 3, 17449] },
    .lucas { root := 2, primeFactors := [2, 19, 104471] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 313] },
    .lucas { root := 14, primeFactors := [2, 7, 53, 661] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 43] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 263] },
    .lucas { root := 11, primeFactors := [2, 5, 31, 337] },
    .lucas { root := 3, primeFactors := [2, 3, 4349] },
    .lucas { root := 3, primeFactors := [2] },
    .lucas { root := 2, primeFactors := [2, 9547] },
    .lucas { root := 11, primeFactors := [2, 3, 757] },
    .lucas { root := 14, primeFactors := [2, 3, 727] },
    .lucas { root := 3, primeFactors := [2, 3, 29, 97] },
    .lucas { root := 2, primeFactors := [2, 3, 37, 43] },
    .lucas { root := 2, primeFactors := [2, 1087] },
    .lucas { root := 7, primeFactors := [2, 3, 157] },
    .lucas { root := 2, primeFactors := [2, 919] },
    .lucas { root := 5, primeFactors := [2, 13, 131] },
    .lucas { root := 5, primeFactors := [2, 1511] },
    .lucas { root := 6, primeFactors := [2, 5, 241] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 17] },
    .lucas { root := 11, primeFactors := [2, 5, 151] },
    .lucas { root := 10, primeFactors := [2, 3] },
    .lucas { root := 11, primeFactors := [2, 3, 5] },
    .lucas { root := 3, primeFactors := [2, 3, 181] },
    .lucas { root := 7, primeFactors := [2, 3, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 7] },
    .lucas { root := 5, primeFactors := [2, 3, 11] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 11] },
    .lucas { root := 3, primeFactors := [2, 5] },
    .lucas { root := 2, primeFactors := [2, 3, 31] },
    .lucas { root := 10, primeFactors := [2, 3, 7] },
    .lucas { root := 10, primeFactors := [2, 3, 13] },
    .lucas { root := 17, primeFactors := [2, 5, 31] },
    .lucas { root := 5, primeFactors := [2, 131] },
    .lucas { root := 3, primeFactors := [2] },
    .lucas { root := 7, primeFactors := [2, 3, 5] },
    .lucas { root := 6, primeFactors := [2, 3, 19] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 2, primeFactors := [2, 3, 5] },
    .lucas { root := 2, primeFactors := [2, 43] },
    .lucas { root := 5, primeFactors := [2, 3, 13] },
    .lucas { root := 6, primeFactors := [2, 3, 5] },
    .lucas { root := 2, primeFactors := [2, 5, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 7] },
    .lucas { root := 2, primeFactors := [2, 53] },
    .lucas { root := 5, primeFactors := [2, 3] },
    .lucas { root := 7, primeFactors := [2, 5, 7] },
    .lucas { root := 2, primeFactors := [2, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 7] },
    .lucas { root := 6, primeFactors := [2, 5] },
    .lucas { root := 2, primeFactors := [2, 3] },
    .lucas { root := 3, primeFactors := [2, 3, 5] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 5, primeFactors := [2, 11] },
    .lucas { root := 2, primeFactors := [2, 3] },
    .lucas { root := 3, primeFactors := [2] },
    .lucas { root := 2, primeFactors := [2, 3] },
    .lucas { root := 2, primeFactors := [2, 5] },
    .lucas { root := 3, primeFactors := [2, 3] },
    .lucas { root := 2, primeFactors := [2] },
    .lucas { root := 2, primeFactors := [2] },
    .lucas { root := 3, primeFactors := [] },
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

theorem pow_eq_one_iff {k : ℕ} (E : EmbeddingDegreeCertificate p r) :
    (p : ZMod r) ^ k = 1 ↔ E.degree ∣ k := by
  rw [← orderOf_dvd_iff_pow_eq_one, E.orderOf_p_eq_degree]

end EmbeddingDegreeCertificate

/-- The exact multiplicative order of `p` modulo `n`, a 255-bit number. -/
def embeddingOrder : ℕ :=
  38597363070118749587565815649802524509998985074711920114140753020356170681456

def embeddingOrderSmallFactors : List ℕ :=
  [2, 2, 2, 2, 71, 131, 373, 3407, 17449, 38189, 1002328039319,
    187019741, 622491383]

def embeddingOrderFactors : List ℕ :=
  embeddingOrderSmallFactors ++ [2624747550333869278416773953]

theorem embeddingOrder_factors : embeddingOrder = embeddingOrderFactors.prod := by
  decide

theorem embeddingOrder_dvd : embeddingOrder ∣ n - 1 := by
  have h : n - 1 = 3 * embeddingOrder := by decide
  rw [h]
  exact ⟨3, by rw [mul_comm]⟩

theorem two_pow_254_lt_embeddingOrder : 2 ^ 254 < embeddingOrder := by
  unfold embeddingOrder
  norm_num

set_option maxRecDepth 4096 in
theorem prime_1002328039319 : Nat.Prime 1002328039319 := by
  primality (cert := .witnesses [
.lucas { root := 5, primeFactors := [2, 3, 347] },
.lucas { root := 2, primeFactors := [2, 5, 16657] },
.lucas { root := 3, primeFactors := [2, 3, 166571] },
.lucas { root := 3, primeFactors := [2, 5, 47, 373, 2998279] },
.lucas { root := 11, primeFactors := [2, 3, 5] },
.lucas { root := 2, primeFactors := [2, 17, 229, 1201] },
.lucas { root := 2, primeFactors := [2, 5, 9350987] },
.lucas { root := 2, primeFactors := [2, 5, 7, 17, 29, 311] },
.lucas { root := 5, primeFactors := [2, 311245691] },
.lucas { root := 7, primeFactors := [2, 3, 5, 263] },
.lucas { root := 11, primeFactors := [2, 5, 31, 337] },
.lucas { root := 2, primeFactors := [2, 19, 104471] },
.lucas { root := 19, primeFactors := [2, 126241, 3969899] },
.lucas { root := 14, primeFactors := [2, 7, 53, 661] },
.lucas { root := 14, primeFactors := [2, 3, 727] },
.lucas { root := 5, primeFactors := [2, 3, 17449] },
.lucas { root := 2, primeFactors := [2, 3, 5, 17] },
.lucas { root := 3, primeFactors := [2] },
])

set_option maxRecDepth 4096 in
theorem prime_187019741 : Nat.Prime 187019741 := by
  primality (cert := .witnesses [
.lucas { root := 5, primeFactors := [2, 3, 347] },
.lucas { root := 2, primeFactors := [2, 5, 16657] },
.lucas { root := 3, primeFactors := [2, 3, 166571] },
.lucas { root := 3, primeFactors := [2, 5, 47, 373, 2998279] },
.lucas { root := 11, primeFactors := [2, 3, 5] },
.lucas { root := 2, primeFactors := [2, 17, 229, 1201] },
.lucas { root := 2, primeFactors := [2, 5, 9350987] },
.lucas { root := 2, primeFactors := [2, 5, 7, 17, 29, 311] },
.lucas { root := 5, primeFactors := [2, 311245691] },
.lucas { root := 7, primeFactors := [2, 3, 5, 263] },
.lucas { root := 11, primeFactors := [2, 5, 31, 337] },
.lucas { root := 2, primeFactors := [2, 19, 104471] },
.lucas { root := 19, primeFactors := [2, 126241, 3969899] },
.lucas { root := 14, primeFactors := [2, 7, 53, 661] },
.lucas { root := 14, primeFactors := [2, 3, 727] },
.lucas { root := 5, primeFactors := [2, 3, 17449] },
.lucas { root := 2, primeFactors := [2, 3, 5, 17] },
.lucas { root := 3, primeFactors := [2] },
])

set_option maxRecDepth 4096 in
theorem prime_622491383 : Nat.Prime 622491383 := by
  primality (cert := .witnesses [
.lucas { root := 5, primeFactors := [2, 3, 347] },
.lucas { root := 2, primeFactors := [2, 5, 16657] },
.lucas { root := 3, primeFactors := [2, 3, 166571] },
.lucas { root := 3, primeFactors := [2, 5, 47, 373, 2998279] },
.lucas { root := 11, primeFactors := [2, 3, 5] },
.lucas { root := 2, primeFactors := [2, 17, 229, 1201] },
.lucas { root := 2, primeFactors := [2, 5, 9350987] },
.lucas { root := 2, primeFactors := [2, 5, 7, 17, 29, 311] },
.lucas { root := 5, primeFactors := [2, 311245691] },
.lucas { root := 7, primeFactors := [2, 3, 5, 263] },
.lucas { root := 11, primeFactors := [2, 5, 31, 337] },
.lucas { root := 2, primeFactors := [2, 19, 104471] },
.lucas { root := 19, primeFactors := [2, 126241, 3969899] },
.lucas { root := 14, primeFactors := [2, 7, 53, 661] },
.lucas { root := 14, primeFactors := [2, 3, 727] },
.lucas { root := 5, primeFactors := [2, 3, 17449] },
.lucas { root := 2, primeFactors := [2, 3, 5, 17] },
.lucas { root := 3, primeFactors := [2] },
])

set_option maxRecDepth 4096 in
theorem embeddingOrderSmallFactors_prime :
    ∀ q ∈ embeddingOrderSmallFactors, q.Prime := by
  have h2 : Nat.Prime 2 := by norm_num
  have h71 : Nat.Prime 71 := by norm_num
  have h131 : Nat.Prime 131 := by norm_num
  have h373 : Nat.Prime 373 := by norm_num
  have h3407 : Nat.Prime 3407 := by norm_num
  have h17449 : Nat.Prime 17449 := by norm_num
  have h38189 : Nat.Prime 38189 := by norm_num
  simp only [embeddingOrderSmallFactors, List.forall_mem_cons]
  exact ⟨h2, h2, h2, h2, h71, h131, h373, h3407, h17449, h38189,
    prime_1002328039319, prime_187019741, prime_622491383, by simp⟩

/-- The 92-bit prime factor of `embeddingOrder`, by a Lucas certificate. -/
theorem big_factor_prime : Nat.Prime 2624747550333869278416773953 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 1297, 16879, 208150935158385979] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 43, 127, 3023, 191039911] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 41, 155317] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 43] },
    .lucas { root := 5, primeFactors := [2, 1511] },
    .lucas { root := 11, primeFactors := [2, 5, 151] },
    .lucas { root := 6, primeFactors := [2, 3, 5] },
    .lucas { root := 3, primeFactors := [2, 3, 7] },
    .lucas { root := 3, primeFactors := [2, 3, 7] },
    .lucas { root := 2, primeFactors := [2, 5] },
    .lucas { root := 3, primeFactors := [2, 3, 29, 97] },
    .lucas { root := 10, primeFactors := [2, 3] },
  ])

theorem embeddingOrderFactors_prime :
    ∀ q ∈ embeddingOrderFactors, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact embeddingOrderSmallFactors_prime q hq
  · simp only [List.mem_singleton] at hq
    subst hq
    exact big_factor_prime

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

set_option maxRecDepth 4096 in
theorem embedding_pow_eq_one : (p : ZMod n) ^ embeddingOrder = 1 := by
  decide

set_option maxRecDepth 4096 in
theorem embedding_pow_div_prime_checks :
    ∀ q ∈ embeddingOrderFactors,
      (p : ZMod n) ^ (embeddingOrder / q) ≠ 1 := by
  decide

theorem embedding_pow_div_prime_ne_one :
    ∀ q : ℕ, q.Prime → q ∣ embeddingOrder →
      (p : ZMod n) ^ (embeddingOrder / q) ≠ 1 := by
  intro q hq hdvd
  have hmem : q ∈ embeddingOrderFactors := by
    apply prime_mem_list_of_dvd_prod hq embeddingOrderFactors_prime
    rwa [← embeddingOrder_factors]
  exact embedding_pow_div_prime_checks q hmem

theorem orderOf_p_eq_embeddingOrder : orderOf (p : ZMod n) = embeddingOrder :=
  orderOf_eq_of_pow_and_pow_div_prime embedding_pow_eq_one embedding_pow_div_prime_ne_one

/-- The explicit P-256 exact embedding-degree certificate. -/
noncomputable def p256EmbeddingCertificate : EmbeddingDegreeCertificate p n where
  degree := embeddingOrder
  r_prime := n_prime
  degree_pos := by
    unfold embeddingOrder
    norm_num
  p_pow_eq_one := embedding_pow_eq_one
  minimal := by
    intro k hk0 hkm hk
    have hdvd : embeddingOrder ∣ k := by
      rw [← orderOf_p_eq_embeddingOrder, orderOf_dvd_iff_pow_eq_one]
      exact hk
    have hle : embeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) hkm

/-- Consolidated P-256 embedding checklist profile. -/
structure P256EmbeddingProfile where
  field_prime : Nat.Prime p
  subgroup_order_prime : Nat.Prime n
  embedding : EmbeddingDegreeCertificate p n
  degree_eq_embeddingOrder : embedding.degree = embeddingOrder
  degree_dvd_pred : embeddingOrder ∣ n - 1
  factors_prime : ∀ q ∈ embeddingOrderFactors, q.Prime
  factors_prod : embeddingOrderFactors.prod = embeddingOrder
  no_tiny_embedding : ∀ k, 0 < k → k < 2 ^ 254 → (p : ZMod n) ^ k ≠ 1

noncomputable def p256EmbeddingProfile : P256EmbeddingProfile where
  field_prime := p_prime
  subgroup_order_prime := n_prime
  embedding := p256EmbeddingCertificate
  degree_eq_embeddingOrder := rfl
  degree_dvd_pred := embeddingOrder_dvd
  factors_prime := embeddingOrderFactors_prime
  factors_prod := embeddingOrder_factors.symm
  no_tiny_embedding := by
    intro k hk0 hk h
    have hdvd : embeddingOrder ∣ k := by
      rw [← orderOf_p_eq_embeddingOrder, orderOf_dvd_iff_pow_eq_one]
      exact h
    have hle : embeddingOrder ≤ k := Nat.le_of_dvd hk0 hdvd
    exact (not_lt_of_ge hle) (lt_trans hk two_pow_254_lt_embeddingOrder)

theorem p256_embeddingDegree_eq :
    orderOf (p : ZMod n) = embeddingOrder :=
  orderOf_p_eq_embeddingOrder

theorem p256_no_embedding_below_two_pow_254 (k : ℕ) (hk0 : 0 < k) (hk : k < 2 ^ 254) :
    (p : ZMod n) ^ k ≠ 1 :=
  p256EmbeddingProfile.no_tiny_embedding k hk0 hk

end P256Checklist
