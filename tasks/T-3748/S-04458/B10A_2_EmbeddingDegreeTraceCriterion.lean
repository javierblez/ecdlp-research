import Mathlib.Tactic.Ring

namespace B10A_2

/-- Inductive congruence lift: if `r ∣ (a - b)`, then `r ∣ (a^k - b^k)` for every `k : ℕ`. -/
theorem dvd_pow_sub_pow (r a b : ℤ) (h : r ∣ a - b) (k : ℕ) : r ∣ a ^ k - b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q1, hq1⟩ := h
    obtain ⟨q2, hq2⟩ := ih
    refine ⟨q1 * a ^ k + b * q2, ?_⟩
    calc a ^ (k + 1) - b ^ (k + 1)
        = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
      _ = (r * q1) * a ^ k + b * (r * q2) := by rw [hq1, hq2]
      _ = r * (q1 * a ^ k + b * q2) := by ring

/-- Exact embedding-degree trace criterion: whenever `r ∣ (p + 1 - t)` (i.e. `p ≡ t - 1 (mod r)`),
    the MOV embedding-degree condition `r ∣ (p^k - 1)` holds iff `r ∣ ((t - 1)^k - 1)`. -/
theorem embedding_degree_iff_trace (r p t : ℤ) (k : ℕ) (hord : r ∣ p + 1 - t) :
    r ∣ p ^ k - 1 ↔ r ∣ (t - 1) ^ k - 1 := by
  have hsub : r ∣ p - (t - 1) := by
    have : p - (t - 1) = p + 1 - t := by ring
    rwa [this]
  obtain ⟨q, hq⟩ := dvd_pow_sub_pow r p (t - 1) hsub k
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - q, ?_⟩
    calc (t - 1) ^ k - 1 = (p ^ k - 1) - (p ^ k - (t - 1) ^ k) := by ring
      _ = r * m - r * q := by rw [hm, hq]
      _ = r * (m - q) := by ring
  · rintro ⟨m, hm⟩
    refine ⟨m + q, ?_⟩
    calc p ^ k - 1 = ((t - 1) ^ k - 1) + (p ^ k - (t - 1) ^ k) := by ring
      _ = r * m + r * q := by rw [hm, hq]
      _ = r * (m + q) := by ring

/-- Supersingular (`t = 0`) and anomalous (`t = 1`) weak-curve corollaries:
    `t = 0 → r ∣ (p^2 - 1)` (MOV `k ≤ 2`), while `t = 1 → r ∣ p` (Smart `p`-adic attack). -/
theorem supersingular_and_anomalous_barriers (r p : ℤ) :
    (r ∣ p + 1 - 0 → r ∣ p ^ 2 - 1) ∧
    (r ∣ p + 1 - 1 → r ∣ p) := by
  constructor
  · intro h
    rw [embedding_degree_iff_trace r p 0 2 h]
    norm_num
  · intro h
    have : p + 1 - 1 = p := by ring
    rwa [this] at h

end B10A_2
