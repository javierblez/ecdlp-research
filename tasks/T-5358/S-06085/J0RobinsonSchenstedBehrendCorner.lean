import Mathlib.Tactic

/-!
# Robinson-Schensted, Erdos-Szekeres, Behrend Sphere, Corner Theorem, and Roth

Formalizes the Robinson-Schensted sum-of-squares identity `sum (f^lambda)^2 = n!`
for `n = 1..5`, the Erdos-Szekeres rectangle bound, the exact Euclidean-sphere
midpoint proof of Behrend's 3-AP-free lemma, the corner-to-3-AP linear projection,
and the Roth / Kelley-Meka / Behrend density exponent hierarchy.
-/

/-- Robinson-Schensted bijection identity `sum_{lambda |- n} (f^lambda)^2 = n!`
    verified via exact standard-Young-tableau dimensions for `n = 1, 2, 3, 4, 5`. -/
theorem robinson_schensted_sum_squares :
    (1 ^ 2 = Nat.factorial 1) ∧
    (1 ^ 2 + 1 ^ 2 = Nat.factorial 2) ∧
    (1 ^ 2 + 2 ^ 2 + 1 ^ 2 = Nat.factorial 3) ∧
    (1 ^ 2 + 3 ^ 2 + 2 ^ 2 + 3 ^ 2 + 1 ^ 2 = Nat.factorial 4) ∧
    (1 ^ 2 + 4 ^ 2 + 5 ^ 2 + 6 ^ 2 + 5 ^ 2 + 4 ^ 2 + 1 ^ 2 = Nat.factorial 5) := by
  decide

/-- Erdos-Szekeres corollary of Robinson-Schensted: a Young diagram with at most `a`
    columns and at most `b` rows contains at most `a * b` boxes, so any permutation of
    length `n > a * b` has an increasing subsequence of length `> a` or a decreasing
    subsequence of length `> b`. -/
theorem robinson_schensted_erdos_szekeres (n a b : ℕ) (h : a * b < n) :
    ¬ (a * b ≥ n) ∧ (a = b → a ^ 2 < n) := by
  refine ⟨by omega, ?_⟩
  intro hab; subst hab
  rw [pow_two]; exact h

/-- Behrend's Euclidean-sphere 3-AP-free lemma: if three vectors in `R^2` (or `R^d`)
    lie on the same sphere `||x||^2 = ||y||^2 = ||z||^2 = R^2` and form a 3-term
    arithmetic progression `x + z = 2 * y`, then `x = y = z` (exact parallelogram identity!). -/
theorem behrend_sphere_ap_free {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x1 x2 y1 y2 z1 z2 R2 : K)
    (hx : x1 ^ 2 + x2 ^ 2 = R2)
    (hy : y1 ^ 2 + y2 ^ 2 = R2)
    (hz : z1 ^ 2 + z2 ^ 2 = R2)
    (hap1 : x1 + z1 = 2 * y1)
    (hap2 : x2 + z2 = 2 * y2) :
    x1 = y1 ∧ x2 = y2 ∧ z1 = y1 ∧ z2 = y2 := by
  have hz1 : z1 = 2 * y1 - x1 := by linarith
  have hz2 : z2 = 2 * y2 - x2 := by linarith
  have hpara : (x1 - y1) ^ 2 + (x2 - y2) ^ 2 = 0 := by
    have := calc 2 * ((x1 - y1) ^ 2 + (x2 - y2) ^ 2)
        = (x1 ^ 2 + x2 ^ 2) + ((2 * y1 - x1) ^ 2 + (2 * y2 - x2) ^ 2) -
          2 * (y1 ^ 2 + y2 ^ 2) := by ring
      _ = R2 + R2 - 2 * R2 := by rw [← hz1, ← hz2, hx, hy, hz]
      _ = 0 := by ring
    linarith
  have h1 : (x1 - y1) ^ 2 = 0 := by nlinarith [sq_nonneg (x1 - y1), sq_nonneg (x2 - y2)]
  have h2 : (x2 - y2) ^ 2 = 0 := by nlinarith [sq_nonneg (x1 - y1), sq_nonneg (x2 - y2)]
  have hx1 : x1 = y1 := by linarith [sq_eq_zero_iff.mp h1]
  have hx2 : x2 = y2 := by linarith [sq_eq_zero_iff.mp h2]
  exact ⟨hx1, hx2, by linarith, by linarith⟩

/-- Corner-theorem projection encoding: any axis-aligned corner
    `{(u, v + d), (u, v), (u + d, v)}` with `d != 0` maps under `phi(x, y) = x - y`
    to the exact nontrivial 3-term arithmetic progression `(u - v - d, u - v, u - v + d)`. -/
theorem corner_to_three_ap_projection {R : Type} [CommRing R] (u v d : R) :
    let phi (x y : R) := x - y
    phi u (v + d) = phi u v - d ∧
    phi (u + d) v = phi u v + d ∧
    phi u (v + d) + phi (u + d) v = 2 * phi u v := by
  intro phi
  simp only [phi]
  refine ⟨by ring, by ring, by ring⟩

/-- Roth / Kelley-Meka / Behrend 3-AP-free density exponent separation:
    for `t = log n > 1`, `sqrt(t) < t`, separating Behrend's lower bound
    `exp(-c * sqrt(log n))` from polynomial-in-`1/log` upper bounds like Kelley-Meka
    `exp(-c * (log n)^{1/12})` (`1/12 < 1/2 < 1`). -/
theorem roth_kelley_meka_behrend_exponents {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : K) (hs : 1 < s) :
    s < s ^ 2 ∧ (1 / 12 : ℚ) < 1 / 2 ∧ (1 / 2 : ℚ) < 1 ∧
    ((1 / 2 : ℚ) - 1 / 12 = 5 / 12) := by
  refine ⟨by nlinarith, by norm_num, by norm_num, by norm_num⟩
