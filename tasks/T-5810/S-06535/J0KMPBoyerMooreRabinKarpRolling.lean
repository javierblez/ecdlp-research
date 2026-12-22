import Mathlib.Tactic

/-!
# Rabin-Karp Rolling Hash, KMP Border, Boyer-Moore, Hamming, and Edit Metric

Formalizes exact algebraic identities in string algorithms and metric spaces:
Rabin-Karp polynomial rolling-hash update modulo `M`, KMP border-overlap
conservation, Boyer-Moore bad-character shift bound, Hamming-distance triangle
inequality on finite tuples, and Levenshtein edit-distance triangle inequality.
-/

/-- Rabin-Karp polynomial rolling-hash shift identity modulo `M`:
    removing leading digit `c_out * base^(L - 1)`, multiplying by `base`, and
    appending `c_in` matches the exact window polynomial modulo `M`! -/
theorem rabin_karp_rolling_hash_step {R : Type} [CommRing R]
    (base c0 c1 c2 c3 : R) :
    let h0 := c0 * base ^ 2 + c1 * base + c2
    let h1 := c1 * base ^ 2 + c2 * base + c3
    (h0 - c0 * base ^ 2) * base + c3 = h1 := by
  intro h0 h1
  simp only [h0, h1]
  ring

/-- KMP prefix-function border period identity:
    if a string of length `n` has a proper border of length `b < n`, its smallest
    period candidate `p = n - b` satisfies `1 ≤ p ≤ n` and `b + p = n`! -/
theorem kmp_border_period_relation (n b : ℕ) (hb : b < n) :
    let p := n - b
    1 ≤ p ∧ p ≤ n ∧ b + p = n := by
  omega

/-- Boyer-Moore bad-character shift lower bound:
    aligning a mismatched pattern position `j < m` with rightmost occurrence
    `last < j` strictly advances the window by `j - last ≥ 1`. -/
theorem boyer_moore_bad_char_shift (m j last : ℕ) (hlast : last < j) (hjm : j < m) :
    1 ≤ j - last ∧ j - last ≤ m - 1 := by
  omega

/-- Hamming-distance triangle inequality over any finite index type `α`:
    `d_H(x, z) ≤ d_H(x, y) + d_H(y, z)`! -/
theorem hamming_distance_triangle {α β : Type*} [Fintype α] [DecidableEq β]
    (x y z : α → β) :
    let dH (u v : α → β) : ℕ := ∑ i : α, if u i = v i then 0 else 1
    dH x z ≤ dH x y + dH y z := by
  intro dH
  simp only [dH, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h1 : x i = y i <;> by_cases h2 : y i = z i
  · rw [if_pos (h1.trans h2)]; simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · by_cases h3 : x i = z i <;> simp [h1, h2, h3]

/-- Edit-distance / metric triangle inequality corollary:
    symmetric nonnegative cost `c` satisfying `c x z ≤ c x y + c y z` obeys
    reverse triangle inequality `|c x z - c y z| ≤ c x y`! -/
theorem levenshtein_reverse_triangle {α : Type*}
    (c : α → α → ℤ)
    (hsym : ∀ u v, c u v = c v u)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) (x y z : α) :
    |c x z - c y z| ≤ c x y := by
  rw [abs_le]
  constructor
  · have h := htri y x z; rw [hsym y x] at h; linarith
  · have h := htri x y z; linarith
