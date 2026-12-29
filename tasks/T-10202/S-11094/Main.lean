import Mathlib.Tactic

namespace ECDLP.SmallTrace

/-- The arithmetic content of "embedding degree greater than 2":
`r` does not divide `p` (so `p` is a unit modulo `r`, and its
multiplicative order modulo `r` is defined), and neither `p - 1`
nor `p ^ 2 - 1` is divisible by `r` (so that order is neither
1 nor 2). -/
def EmbeddingDegreeGtTwo (p r : ℕ) : Prop :=
  ¬ (r : ℤ) ∣ (p : ℤ) ∧
  ¬ (r : ℤ) ∣ (p : ℤ) - 1 ∧
  ¬ (r : ℤ) ∣ (p : ℤ) ^ 2 - 1

/-- A positive divisor of a nonzero integer is at most its
absolute value. -/
theorem dvd_le_abs {r : ℕ} {c : ℤ} (hr : 0 < r) (hc : c ≠ 0)
    (h : (r : ℤ) ∣ c) : (r : ℤ) ≤ |c| := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    exact hc hk
  have hk1 : 1 ≤ |k| := by
    have := abs_pos.mpr hk0
    omega
  have hcast : (0 : ℤ) < r := by exact_mod_cast hr
  have habs : |c| = (r : ℤ) * |k| := by
    rw [hk, abs_mul, abs_of_pos hcast]
  rw [habs]
  nlinarith [hk1, hcast]

/-- Parity of the trace.  Here `p > 3` is prime, `r` is an odd
prime, and `r = p + 1 - t` is the prime-order curve equation
`#E(F_p) = p + 1 - t` with `r = #E(F_p)`.  Then `t` is odd:
`p + 1` is even and `r` is odd. -/
theorem trace_odd {p r : ℕ} {t : ℤ}
    (hp3 : 3 < p) (hp : Nat.Prime p)
    (hr_odd : Odd r) (_hr : Nat.Prime r)
    (hcurve : (r : ℤ) = (p : ℤ) + 1 - t) : Odd t := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hp_odd
  obtain ⟨b, hb⟩ := hr_odd
  refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
  have ha' : (p : ℤ) = 2 * (a : ℤ) + 1 := by
    have : (p : ℤ) = ((2 * a + 1 : ℕ) : ℤ) := by rw [ha]
    push_cast at this
    linarith
  have hb' : (r : ℤ) = 2 * (b : ℤ) + 1 := by
    have : (r : ℤ) = ((2 * b + 1 : ℕ) : ℤ) := by rw [hb]
    push_cast at this
    linarith
  linarith

/-- Small-trace classification.  Parity alone does not bound the
trace; under the explicit small-trace bound `|t| ≤ 5`, an odd
trace is one of `-5, -3, -1, 1, 3, 5`. -/
theorem small_trace_classification {t : ℤ}
    (ht_odd : Odd t) (ht_small : |t| ≤ 5) :
    t = -5 ∨ t = -3 ∨ t = -1 ∨ t = 1 ∨ t = 3 ∨ t = 5 := by
  obtain ⟨k, hk⟩ := ht_odd
  have h1 : -5 ≤ t := neg_le_of_abs_le ht_small
  have h2 : t ≤ 5 := le_of_abs_le ht_small
  omega

/-- The `|t| ≤ 3` special case, recovered from the general bound. -/
theorem small_trace_classification_three {t : ℤ}
    (ht_odd : Odd t) (ht_small : |t| ≤ 3) :
    t = -3 ∨ t = -1 ∨ t = 1 ∨ t = 3 := by
  obtain ⟨k, hk⟩ := ht_odd
  have h1 : -3 ≤ t := neg_le_of_abs_le ht_small
  have h2 : t ≤ 3 := le_of_abs_le ht_small
  omega

/-- The anomalous case: `t = 1` if and only if `r = p`, given
`r = p + 1 - t`.  This is exactly where the Smart anomalous
criterion would apply and where the embedding degree
`ord_r(p)` is undefined. -/
theorem anomalous_iff {p r : ℕ} {t : ℤ}
    (hcurve : (r : ℤ) = (p : ℤ) + 1 - t) :
    t = 1 ↔ r = p := by
  constructor
  · intro ht
    have : (r : ℤ) = (p : ℤ) := by rw [hcurve, ht]; ring
    exact_mod_cast this
  · intro hrp
    have : (r : ℤ) = (p : ℤ) := by exact_mod_cast hrp
    linarith

/-- The first small exception: `p = 5`, `r = 3`, `t = 3`
satisfies `r = p + 1 - t` and `r ∣ p ^ 2 - 1` (indeed
`ord_3(5) = 2`), so it must be excluded from the
embedding-degree conclusion.  Note `r = 3` here, so this case
lies outside the `r > 3` regime. -/
theorem exception_p5_r3 :
    (3 : ℤ) = (5 : ℤ) + 1 - 3 ∧ (3 : ℤ) ∣ (5 : ℤ) ^ 2 - 1 ∧
    ¬ (3 : ℤ) ∣ (5 : ℤ) - 1 := by
  norm_num

/-- The second small exception: `p = 7`, `r = 3`, `t = 5`
satisfies `r = p + 1 - t` and `r ∣ p ^ 2 - 1` (indeed
`ord_3(7) = 1`), and `r ∣ p - 1` as well.  This is the extra
`t = 5` row; it is the only new embedding-degree exception
introduced by extending the trace bound from `3` to `5`. -/
theorem exception_p7_r3_t5 :
    (3 : ℤ) = (7 : ℤ) + 1 - 5 ∧
    (3 : ℤ) ∣ (7 : ℤ) ^ 2 - 1 ∧
    (3 : ℤ) ∣ (7 : ℤ) - 1 := by
  norm_num

/-- Embedding degree greater than 2 for the non-anomalous small
traces with `|t| ≤ 5`.  With `p > 3` prime, `r` an odd prime,
`r = p + 1 - t`, and
`t ∈ {-5, -3, -1, 3, 5}`, the only cases with `r ∣ p ^ 2 - 1`
are `(p, r, t) = (5, 3, 3)` and `(7, 3, 5)`.  Outside them,
`r` divides neither `p`, `p - 1`, nor `p ^ 2 - 1`.

Proof: `p = r + t - 1`, so each divisibility reduces to `r`
dividing a small constant:
`t = 5`: `r ∣ 4`, `r ∣ 3`, `r ∣ 15`;
`t = 3`: `r ∣ 2`, `r ∣ 1`, `r ∣ 3`;
`t = -1`: `r ∣ 2`, `r ∣ 3`, `r ∣ 3`;
`t = -3`: `r ∣ 4`, `r ∣ 5`, `r ∣ 15`;
`t = -5`: `r ∣ 6`, `r ∣ 7`, `r ∣ 35`.
Since `r` is an odd prime, `r ≥ 3`, and `p > 3` plus primality
of `p` rule out the residual small cases except the two
exceptions. -/
theorem embedding_degree_gt_two {p r : ℕ} {t : ℤ}
    (hp3 : 3 < p) (_hp : Nat.Prime p)
    (hr_odd : Odd r) (hr : Nat.Prime r)
    (hcurve : (r : ℤ) = (p : ℤ) + 1 - t)
    (ht : t = -5 ∨ t = -3 ∨ t = -1 ∨ t = 3 ∨ t = 5)
    (hnot : ¬ ((p = 5 ∧ r = 3) ∨ (p = 7 ∧ r = 3))) :
    EmbeddingDegreeGtTwo p r := by
  have hr3 : 3 ≤ r := by
    have h2 : r ≠ 2 := by
      rintro rfl
      exact absurd hr_odd (by decide)
    have := hr.two_le
    omega
  have hrpos : 0 < r := by omega
  have hpeq : (p : ℤ) = (r : ℤ) + t - 1 := by linarith
  -- Each divisibility hypothesis yields `r ∣ c` for a small
  -- constant `c`, hence `r ≤ |c|`.
  have key : ∀ c : ℤ, c ≠ 0 → (r : ℤ) ∣ c → (r : ℤ) ≤ |c| :=
    fun c hc h => dvd_le_abs hrpos hc h
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · -- t = -5, so p = r - 6.
    have hp_eq : (p : ℤ) = (r : ℤ) - 6 := by rw [hpeq]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro hdiv
      have h6 : (r : ℤ) ∣ 6 := by
        have h := dvd_sub (dvd_refl (r : ℤ)) hdiv
        rw [hp_eq] at h
        have : (r : ℤ) - ((r : ℤ) - 6) = 6 := by ring
        rwa [this] at h
      have hle := key 6 (by norm_num) h6
      norm_num at hle
      interval_cases r
      · omega
      · norm_num at h6
      · norm_num at h6
      · omega
    · intro hdiv
      have h7 : (r : ℤ) ∣ 7 := by
        have h := dvd_sub (dvd_refl (r : ℤ)) hdiv
        rw [hp_eq] at h
        have : (r : ℤ) - ((r : ℤ) - 6 - 1) = 7 := by ring
        rwa [this] at h
      have hle := key 7 (by norm_num) h7
      norm_num at hle
      interval_cases r
      · norm_num at h7
      · norm_num at h7
      · norm_num at h7
      · norm_num at h7
      · omega
    · intro hdiv
      have h35 : (r : ℤ) ∣ 35 := by
        have h := dvd_sub hdiv (dvd_mul_right (r : ℤ) ((r : ℤ) - 12))
        rw [hp_eq] at h
        have : ((r : ℤ) - 6) ^ 2 - 1 - (r : ℤ) * ((r : ℤ) - 12) = 35 := by
          ring
        rwa [this] at h
      have hle := key 35 (by norm_num) h35
      norm_num at hle
      have h35_or : r = 5 ∨ r = 7 := by
        interval_cases r <;> norm_num at h35 <;> tauto
      rcases h35_or with rfl | rfl <;> omega
  · -- t = -3, so p = r - 4.
    have hp_eq : (p : ℤ) = (r : ℤ) - 4 := by rw [hpeq]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro hdiv
      have h4 : (r : ℤ) ∣ 4 := by
        have h := dvd_sub (dvd_refl (r : ℤ)) hdiv
        rw [hp_eq] at h
        have : (r : ℤ) - ((r : ℤ) - 4) = 4 := by ring
        rwa [this] at h
      have hle := key 4 (by norm_num) h4
      norm_num at hle
      interval_cases r
      · norm_num at h4
      · exact (by decide : ¬ Odd (4 : ℕ)) hr_odd
    · intro hdiv
      have h5 : (r : ℤ) ∣ 5 := by
        have h := dvd_sub (dvd_refl (r : ℤ)) hdiv
        rw [hp_eq] at h
        have : (r : ℤ) - ((r : ℤ) - 4 - 1) = 5 := by ring
        rwa [this] at h
      have hle := key 5 (by norm_num) h5
      norm_num at hle
      interval_cases r
      · omega
      · norm_num at h5
      · omega
    · intro hdiv
      have h15 : (r : ℤ) ∣ 15 := by
        have h := dvd_sub hdiv (dvd_mul_right (r : ℤ) ((r : ℤ) - 8))
        rw [hp_eq] at h
        have : ((r : ℤ) - 4) ^ 2 - 1 - (r : ℤ) * ((r : ℤ) - 8) = 15 := by
          ring
        rwa [this] at h
      have hle := key 15 (by norm_num) h15
      norm_num at hle
      have h15_or : r = 3 ∨ r = 5 := by
        interval_cases r <;> norm_num at h15 <;> tauto
      rcases h15_or with rfl | rfl <;> omega
  · -- t = -1, so p = r - 2.
    have hp_eq : (p : ℤ) = (r : ℤ) - 2 := by rw [hpeq]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro hdiv
      have h2 : (r : ℤ) ∣ 2 := by
        have h := dvd_sub (dvd_refl (r : ℤ)) hdiv
        rw [hp_eq] at h
        have : (r : ℤ) - ((r : ℤ) - 2) = 2 := by ring
        rwa [this] at h
      have hle := key 2 (by norm_num) h2
      norm_num at hle
      omega
    · intro hdiv
      have h3 : (r : ℤ) ∣ 3 := by
        have h := dvd_sub (dvd_refl (r : ℤ)) hdiv
        rw [hp_eq] at h
        have : (r : ℤ) - ((r : ℤ) - 2 - 1) = 3 := by ring
        rwa [this] at h
      have hle := key 3 (by norm_num) h3
      norm_num at hle
      interval_cases r
      norm_num at hp_eq
      omega
    · intro hdiv
      have h3 : (r : ℤ) ∣ 3 := by
        have h := dvd_sub hdiv (dvd_mul_right (r : ℤ) ((r : ℤ) - 4))
        rw [hp_eq] at h
        have : ((r : ℤ) - 2) ^ 2 - 1 - (r : ℤ) * ((r : ℤ) - 4) = 3 := by
          ring
        rwa [this] at h
      have hle := key 3 (by norm_num) h3
      norm_num at hle
      interval_cases r
      norm_num at hp_eq
      omega
  · -- t = 3, so p = r + 2.
    have hp_eq : (p : ℤ) = (r : ℤ) + 2 := by rw [hpeq]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro hdiv
      have h2 : (r : ℤ) ∣ 2 := by
        have h := dvd_sub hdiv (dvd_refl (r : ℤ))
        rw [hp_eq] at h
        have : (r : ℤ) + 2 - (r : ℤ) = 2 := by ring
        rwa [this] at h
      have hle := key 2 (by norm_num) h2
      norm_num at hle
      omega
    · intro hdiv
      have h1 : (r : ℤ) ∣ 1 := by
        have h := dvd_sub hdiv (dvd_refl (r : ℤ))
        rw [hp_eq] at h
        have : (r : ℤ) + 2 - 1 - (r : ℤ) = 1 := by ring
        rwa [this] at h
      have hle := key 1 (by norm_num) h1
      norm_num at hle
      omega
    · intro hdiv
      have h3 : (r : ℤ) ∣ 3 := by
        have h := dvd_sub hdiv (dvd_mul_right (r : ℤ) ((r : ℤ) + 4))
        rw [hp_eq] at h
        have : ((r : ℤ) + 2) ^ 2 - 1 - (r : ℤ) * ((r : ℤ) + 4) = 3 := by
          ring
        rwa [this] at h
      have hle := key 3 (by norm_num) h3
      norm_num at hle
      interval_cases r
      norm_num at hp_eq
      -- r = 3 forces p = 5, the excluded exception.
      have hp5 : p = 5 := by
        have : (p : ℤ) = 5 := by linarith
        exact_mod_cast this
      exact hnot (Or.inl ⟨hp5, rfl⟩)
  · -- t = 5, so p = r + 4.
    have hp_eq : (p : ℤ) = (r : ℤ) + 4 := by rw [hpeq]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro hdiv
      have h4 : (r : ℤ) ∣ 4 := by
        have h := dvd_sub hdiv (dvd_refl (r : ℤ))
        rw [hp_eq] at h
        have : (r : ℤ) + 4 - (r : ℤ) = 4 := by ring
        rwa [this] at h
      have hle := key 4 (by norm_num) h4
      norm_num at hle
      interval_cases r
      · norm_num at h4
      · exact (by decide : ¬ Odd (4 : ℕ)) hr_odd
    · intro hdiv
      have h3 : (r : ℤ) ∣ 3 := by
        have h := dvd_sub hdiv (dvd_refl (r : ℤ))
        rw [hp_eq] at h
        have : (r : ℤ) + 4 - 1 - (r : ℤ) = 3 := by ring
        rwa [this] at h
      have hle := key 3 (by norm_num) h3
      norm_num at hle
      have hr_eq : r = 3 := by omega
      have hp7 : p = 7 := by omega
      exact hnot (Or.inr ⟨hp7, hr_eq⟩)
    · intro hdiv
      have h15 : (r : ℤ) ∣ 15 := by
        have h := dvd_sub hdiv (dvd_mul_right (r : ℤ) ((r : ℤ) + 8))
        rw [hp_eq] at h
        have : ((r : ℤ) + 4) ^ 2 - 1 - (r : ℤ) * ((r : ℤ) + 8) = 15 := by
          ring
        rwa [this] at h
      have hle := key 15 (by norm_num) h15
      norm_num at hle
      have h3or5 : r = 3 ∨ r = 5 := by
        interval_cases r <;> norm_num at h15 <;> tauto
      rcases h3or5 with hr3 | hr5
      · -- r = 3 forces p = 7, the excluded exception.
        have hp7 : p = 7 := by omega
        exact hnot (Or.inr ⟨hp7, hr3⟩)
      · -- r = 5 forces p = 9, which is not prime.
        have hp9 : p = 9 := by omega
        have hnotprime : ¬ Nat.Prime 9 := by norm_num
        exact hnotprime (by simpa [hp9] using _hp)

/-- Exact enumeration of the pairs with `r ∣ p ^ 2 - 1` for
`t ∈ {-5, -3, -1, 3, 5}`: precisely `(p, r, t) = (5, 3, 3)`
and `(7, 3, 5)`. -/
theorem dvd_p2_minus_one_iff_exception {p r : ℕ} {t : ℤ}
    (hp3 : 3 < p) (hp : Nat.Prime p)
    (hr_odd : Odd r) (hr : Nat.Prime r)
    (hcurve : (r : ℤ) = (p : ℤ) + 1 - t)
    (ht : t = -5 ∨ t = -3 ∨ t = -1 ∨ t = 3 ∨ t = 5) :
    (r : ℤ) ∣ (p : ℤ) ^ 2 - 1 ↔
      (t = 3 ∧ p = 5 ∧ r = 3) ∨ (t = 5 ∧ p = 7 ∧ r = 3) := by
  constructor
  · intro hdvd
    by_contra hex
    have hnot : ¬ ((p = 5 ∧ r = 3) ∨ (p = 7 ∧ r = 3)) := by
      rintro (⟨hp5, hr3⟩ | ⟨hp7, hr3⟩)
      · have ht3 : t = 3 := by
          have h := hcurve
          rw [hp5, hr3] at h
          norm_num at h
          omega
        exact hex (Or.inl ⟨ht3, hp5, hr3⟩)
      · have ht5 : t = 5 := by
          have h := hcurve
          rw [hp7, hr3] at h
          norm_num at h
          omega
        exact hex (Or.inr ⟨ht5, hp7, hr3⟩)
    exact (embedding_degree_gt_two hp3 hp hr_odd hr hcurve ht hnot).2.2 hdvd
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

/-- Combined classification: for `p > 3` prime, `r` an odd prime
with `r = p + 1 - t` (the prime-order curve equation), and the
small-trace bound `|t| ≤ 5`, the trace is in
`{-5, -3, -1, 1, 3, 5}`; `t = 1` iff `r = p` (anomalous, Smart
criterion, embedding degree undefined); and for
`t ∈ {-5, -3, -1, 3, 5}` outside the two exceptions
`(p, r) = (5, 3)` and `(7, 3)`, the embedding degree is greater
than 2, so the MOV `k ≤ 2` criterion does not apply.  In
particular, if `r > 3` neither exception can occur. -/
theorem small_trace_prime_order_classification {p r : ℕ} {t : ℤ}
    (hp3 : 3 < p) (hp : Nat.Prime p)
    (hr_odd : Odd r) (hr : Nat.Prime r)
    (hcurve : (r : ℤ) = (p : ℤ) + 1 - t)
    (ht_small : |t| ≤ 5) :
    (t = -5 ∨ t = -3 ∨ t = -1 ∨ t = 1 ∨ t = 3 ∨ t = 5) ∧
    (t = 1 ↔ r = p) ∧
    ((t = -5 ∨ t = -3 ∨ t = -1 ∨ t = 3 ∨ t = 5) →
      ¬ ((p = 5 ∧ r = 3) ∨ (p = 7 ∧ r = 3)) →
        EmbeddingDegreeGtTwo p r) := by
  refine ⟨?_, anomalous_iff hcurve, ?_⟩
  · exact small_trace_classification
      (trace_odd hp3 hp hr_odd hr hcurve) ht_small
  · intro ht hnot
    exact embedding_degree_gt_two hp3 hp hr_odd hr hcurve ht hnot

/-- The `r > 3` form: neither `(5, 3)` nor `(7, 3)` is possible,
so for `t ∈ {-5, -3, -1, 3, 5}` the embedding degree is greater
than 2 unconditionally. -/
theorem embedding_degree_gt_two_of_r_gt_three {p r : ℕ} {t : ℤ}
    (hp3 : 3 < p) (hp : Nat.Prime p)
    (hr_odd : Odd r) (hr : Nat.Prime r) (hr3 : 3 < r)
    (hcurve : (r : ℤ) = (p : ℤ) + 1 - t)
    (ht : t = -5 ∨ t = -3 ∨ t = -1 ∨ t = 3 ∨ t = 5) :
    EmbeddingDegreeGtTwo p r := by
  apply embedding_degree_gt_two hp3 hp hr_odd hr hcurve ht
  rintro (h | h) <;> rcases h with ⟨-, rfl⟩ <;> omega

end ECDLP.SmallTrace
