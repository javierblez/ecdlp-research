import Mathlib

namespace EmbDegree

/-- A prime divisor of `15` is either `3` or `5`. -/
lemma prime_dvd_fifteen {r : ℕ} (hr : Nat.Prime r) (h : r ∣ 15) : r = 3 ∨ r = 5 := by
  have h2 : 2 ≤ r := hr.two_le
  have hle : r ≤ 15 := Nat.le_of_dvd (by norm_num) h
  interval_cases r <;> try norm_num at h <;> try norm_num at hr <;> norm_num

/-- A prime divisor of `3` is `3`. -/
lemma prime_dvd_three {r : ℕ} (hr : Nat.Prime r) (h : r ∣ 3) : r = 3 := by
  have h2 : 2 ≤ r := hr.two_le
  have hle : r ≤ 3 := Nat.le_of_dvd (by norm_num) h
  interval_cases r <;> try norm_num at h <;> try norm_num at hr <;> norm_num

/-- The embedding-degree bound for prime-order traces `t ∈ {-3, -1, 3}`.

For `p > 3` prime, `r = p + 1 - t` prime, `(p, r) ≠ (5, 3)`, the multiplicative
order of `p` modulo the prime `r` is at least `3`: indeed `k = 1` would force
`r ∣ p - 1` and `k = 2` would force `r ∣ p^2 - 1`, and both are impossible here.

The proof uses `p ≡ t - 1 (mod r)` and the identities
`p - 1 ≡ t - 2` and `p^2 - 1 ≡ t(t - 2) (mod r)`, reducing to the tiny
numerals `1, 3, 5, 15`; the only solution of `r ∣ t(t-2)` is `t = 3`, `r = 3`,
`p = 5`, which is excluded by `hneq`.

Since `p` is coprime to `r` (`p ≠ r` and both prime), `r ∤ p - 1` and
`r ∤ p^2 - 1` are exactly the statements that the order is not `1` or `2`,
hence is at least `3`. -/
theorem emb_degree_ge_three (p r : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p) (hr : Nat.Prime r)
    (t : ℤ) (ht : t = -3 ∨ t = -1 ∨ t = 3)
    (hrdef : (r : ℤ) = (p : ℤ) + 1 - t)
    (hneq : (p, r) ≠ (5, 3)) :
    ¬ r ∣ (p - 1) ∧ ¬ r ∣ (p ^ 2 - 1) := by
  constructor
  · intro h1
    rcases ht with h | h | h
    · -- t = -3: r = p + 4 > p - 1
      rw [h] at hrdef
      have hrn : r = p + 4 := by omega
      have hle : r ≤ p - 1 := Nat.le_of_dvd (by omega) h1
      omega
    · -- t = -1: r = p + 2 > p - 1
      rw [h] at hrdef
      have hrn : r = p + 2 := by omega
      have hle : r ≤ p - 1 := Nat.le_of_dvd (by omega) h1
      omega
    · -- t = 3: p = r + 2, so p - 1 = r + 1, hence r ∣ 1
      rw [h] at hrdef
      have hpn : p = r + 2 := by omega
      have hp1 : p - 1 = r + 1 := by omega
      rw [hp1] at h1
      have hdiv1 : r ∣ 1 := by
        have := Nat.dvd_sub h1 (dvd_refl r)
        simpa using this
      have hr1 : r = 1 := Nat.dvd_one.mp hdiv1
      omega
  · rcases ht with h | h | h
    · -- t = -3: r = p + 4, so p^2 - 1 = r(r-8) + 15, hence r ∣ 15,
      -- but r = p + 4 ≥ 9, while prime divisors of 15 are 3 and 5
      rw [h] at hrdef
      have hpz : (p : ℤ) = (r : ℤ) - 4 := by linarith
      intro h2
      have h2z : (r : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
        rcases h2 with ⟨k, hk⟩
        have hp2ge : 1 ≤ p ^ 2 := by nlinarith [hp3]
        have hk' : p ^ 2 = r * k + 1 := by omega
        have hkZ : (p : ℤ) ^ 2 = (r : ℤ) * (k : ℤ) + 1 := by exact_mod_cast hk'
        refine ⟨k, ?_⟩
        omega
      have hcalc : (p : ℤ) ^ 2 - 1 = (r : ℤ) * ((r : ℤ) - 8) + 15 := by
        rw [hpz]
        ring
      rw [hcalc] at h2z
      have hmul : (r : ℤ) ∣ (r : ℤ) * ((r : ℤ) - 8) := ⟨r - 8, by ring⟩
      have h15z : (r : ℤ) ∣ 15 := by
        have h := dvd_sub h2z hmul
        simpa using h
      have h15 : r ∣ 15 := by exact_mod_cast h15z
      rcases prime_dvd_fifteen hr h15 with r3 | r5
      · have hrn : r = p + 4 := by omega
        omega
      · have hrn : r = p + 4 := by omega
        omega
    · -- t = -1: r = p + 2, so p^2 - 1 = r(r-4) + 3, hence r ∣ 3,
      -- but r = p + 2 ≥ 7
      rw [h] at hrdef
      have hpz : (p : ℤ) = (r : ℤ) - 2 := by linarith
      intro h2
      have h2z : (r : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
        rcases h2 with ⟨k, hk⟩
        have hp2ge : 1 ≤ p ^ 2 := by nlinarith [hp3]
        have hk' : p ^ 2 = r * k + 1 := by omega
        have hkZ : (p : ℤ) ^ 2 = (r : ℤ) * (k : ℤ) + 1 := by exact_mod_cast hk'
        refine ⟨k, ?_⟩
        omega
      have hcalc : (p : ℤ) ^ 2 - 1 = (r : ℤ) * ((r : ℤ) - 4) + 3 := by
        rw [hpz]
        ring
      rw [hcalc] at h2z
      have hmul : (r : ℤ) ∣ (r : ℤ) * ((r : ℤ) - 4) := ⟨r - 4, by ring⟩
      have h3z : (r : ℤ) ∣ 3 := by
        have h := dvd_sub h2z hmul
        simpa using h
      have h3 : r ∣ 3 := by exact_mod_cast h3z
      have hr3 : r = 3 := prime_dvd_three hr h3
      have hrn : r = p + 2 := by omega
      omega
    · -- t = 3: p = r + 2, so p^2 - 1 = r(r+4) + 3, hence r ∣ 3
      rw [h] at hrdef
      have hpz : (p : ℤ) = (r : ℤ) + 2 := by linarith
      intro h2
      have h2z : (r : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
        rcases h2 with ⟨k, hk⟩
        have hp2ge : 1 ≤ p ^ 2 := by nlinarith [hp3]
        have hk' : p ^ 2 = r * k + 1 := by omega
        have hkZ : (p : ℤ) ^ 2 = (r : ℤ) * (k : ℤ) + 1 := by exact_mod_cast hk'
        refine ⟨k, ?_⟩
        omega
      have hcalc : (p : ℤ) ^ 2 - 1 = (r : ℤ) * ((r : ℤ) + 4) + 3 := by
        rw [hpz]
        ring
      rw [hcalc] at h2z
      have hmul : (r : ℤ) ∣ (r : ℤ) * ((r : ℤ) + 4) := ⟨r + 4, by ring⟩
      have h3z : (r : ℤ) ∣ 3 := by
        have h := dvd_sub h2z hmul
        simpa using h
      have h3 : r ∣ 3 := by exact_mod_cast h3z
      have hr3 : r = 3 := prime_dvd_three hr h3
      have hp5 : p = 5 := by omega
      exact hneq (by simp [hp5, hr3])

/-- The excluded exceptional case `(p, r) = (5, 3)` (with `t = 3`) really has
embedding degree `2`: `3 | 5^2 - 1`, so the conclusion of the main theorem fails
there. This isolates the single exceptional pair. -/
theorem emb_degree_five_three_exception :
    (5 : ℤ) + 1 - 3 = 3 ∧ Nat.Prime 5 ∧ Nat.Prime 3 ∧ 3 ∣ (5 : ℤ) ^ 2 - 1 := by
  norm_num

end EmbDegree