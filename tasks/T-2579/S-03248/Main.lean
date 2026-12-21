import Mathlib

/-!
# T-2579: Rectangular BSGS soundness, completeness, and the exact AM-GM time-memory bound
-/

namespace BSGS

/-- **BSGS collision soundness**: if a giant step `Q - [i*m]P` equals a baby step `[j]P`,
then `[i*m + j]P = Q` (the candidate scalar is correct). -/
theorem bsgs_collision_sound {G : Type*} [AddCommGroup G] (P Q : G) (m i j : ℕ)
    (h : Q - (i * m) • P = j • P) : (i * m + j) • P = Q := by
  rw [add_nsmul, ← h]
  abel

/-- **BSGS completeness**: for `0 ≤ n < m*L` (with `m > 0`), the Euclidean split
`n = (n/m)*m + n % m` gives `j = n % m < m`, `i = n/m < L`, and the collision
`[n]P - [i*m]P = [j]P`. -/
theorem bsgs_completeness {G : Type*} [AddCommGroup G] (P : G) (m L n : ℕ) (hm : 0 < m)
    (hn : n < m * L) :
    n % m < m ∧ n / m < L ∧ (n • P : G) - (n / m * m) • P = (n % m) • P := by
  refine ⟨Nat.mod_lt n hm, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hm]
    rw [mul_comm] at hn
    exact hn
  · have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
    have h1 : n • P = (n / m * m) • P + (n % m) • P := by
      rw [← add_nsmul, show n / m * m + n % m = n by rw [mul_comm]; exact hdiv]
    rw [h1]
    abel

/-- **Exact AM-GM time-memory lower bound**: whenever `M * L ≥ r`,
`(M + L)^2 ≥ 4 * r`. -/
theorem bsgs_am_gm_lower_bound (r M L : ℕ) (h : r ≤ M * L) : 4 * r ≤ (M + L) ^ 2 := by
  have h' : (r : ℤ) ≤ (M : ℤ) * (L : ℤ) := by exact_mod_cast h
  have hsq : (0 : ℤ) ≤ ((M : ℤ) - L) ^ 2 := sq_nonneg _
  have hcast : ((4 * r : ℕ) : ℤ) ≤ (((M + L) ^ 2 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

end BSGS
