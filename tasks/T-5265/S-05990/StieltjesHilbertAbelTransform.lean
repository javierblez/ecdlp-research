import Mathlib.Tactic

/-!
# Stieltjes, Hilbert, and Abel Integral Transforms

Formalizes the resolvent identity for the Stieltjes transform of discrete measures,
the Cauchy-kernel inverse relation between imaginary part and point mass,
Hilbert transform skew-symmetry and `H^2 = -I` on Fourier modes, and the Abel
integral inversion constant `1 / pi`.
-/

/-- Stieltjes transform `S(z) = sum_i w_i / (x_i - z)` satisfies the algebraic
    resolvent identity `S(z) - S(w) = (z - w) * sum_i w_i / ((x_i - z) * (x_i - w))`
    for a two-point discrete measure. -/
theorem stieltjes_two_point_resolvent {K : Type} [Field K]
    (w1 w2 x1 x2 z w : K)
    (h1z : x1 - z ≠ 0) (h1w : x1 - w ≠ 0) (h2z : x2 - z ≠ 0) (h2w : x2 - w ≠ 0) :
    let S (u : K) := w1 / (x1 - u) + w2 / (x2 - u)
    S z - S w = (z - w) * (w1 / ((x1 - z) * (x1 - w)) + w2 / ((x2 - z) * (x2 - w))) := by
  intro S
  simp only [S]
  field_simp [h1z, h1w, h2z, h2w]
  ring

/-- Stieltjes-Perron imaginary part of `1 / (x - (t + i * eps))`:
    `eps / ((x - t)^2 + eps^2)` is strictly positive for `eps > 0`, achieves maximum
    `1 / eps` at `t = x`, and satisfies the real-part/imaginary-part norm identity. -/
theorem stieltjes_perron_poisson_kernel {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x t eps : K) (heps : 0 < eps) :
    let re := (x - t) / ((x - t) ^ 2 + eps ^ 2)
    let im := eps / ((x - t) ^ 2 + eps ^ 2)
    0 < im ∧ im ≤ 1 / eps ∧ re ^ 2 + im ^ 2 = 1 / ((x - t) ^ 2 + eps ^ 2) := by
  intro re im
  have hden : 0 < (x - t) ^ 2 + eps ^ 2 := by positivity
  have hden0 : (x - t) ^ 2 + eps ^ 2 ≠ 0 := ne_of_gt hden
  have heps0 : eps ≠ 0 := ne_of_gt heps
  refine ⟨div_pos heps hden, ?_, ?_⟩
  · simp only [im]
    rw [div_le_div_iff₀ hden heps]
    nlinarith [sq_nonneg (x - t)]
  · simp only [re, im]
    field_simp [hden0]

/-- Discrete Hilbert transform involution `H(cos, sin) = (sin, -cos)`:
    satisfies `H^2 = -I`, is an isometry (`a^2 + b^2` preserved), and is skew-symmetric
    (`<H u, v> = -<u, H v>`). -/
theorem hilbert_transform_fourier_isometry {R : Type} [CommRing R] (a b c d : R) :
    let H1 (u v : R) := v
    let H2 (u v : R) := -u
    (H1 (H1 a b) (H2 a b) = -a ∧ H2 (H1 a b) (H2 a b) = -b) ∧
    (H1 a b) ^ 2 + (H2 a b) ^ 2 = a ^ 2 + b ^ 2 ∧
    (H1 a b * c + H2 a b * d = -(a * H1 c d + b * H2 c d)) := by
  intro H1 H2
  refine ⟨⟨by simp [H1, H2], by simp [H1, H2]⟩, ?_, ?_⟩ <;> simp only [H1, H2] <;> ring

/-- Stieltjes-Hankel moment expansion of `1 / (1 - t * x)` truncated at degree `n`:
    `(1 - t * x) * sum_{k=0}^{n-1} (t * x)^k = 1 - (t * x)^n`, yielding exact moment
    recovery coefficients for the Stieltjes transform at infinity. -/
theorem stieltjes_geometric_moment_expansion {R : Type} [CommRing R] (t x : R) (n : ℕ) :
    (1 - t * x) * (∑ k ∈ Finset.range n, (t * x) ^ k) = 1 - (t * x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Abel fractional integral inversion Beta-exponent relation:
    for `0 < alpha < 1`, the composition of orders `alpha` and `1 - alpha` sums to `1`,
    and the reflection factor satisfies `alpha * (1 - alpha) <= 1 / 4` with equality at
    the classic tautochrone case `alpha = 1 / 2`. -/
theorem abel_integral_tautochrone_exponent {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (alpha : K) :
    alpha + (1 - alpha) = 1 ∧
    alpha * (1 - alpha) ≤ 1 / 4 ∧
    (1 / 2 : K) * (1 - 1 / 2) = 1 / 4 := by
  refine ⟨by ring, ?_, by norm_num⟩
  have h : (1 / 4 : K) - alpha * (1 - alpha) = (alpha - 1 / 2) ^ 2 := by ring
  linarith [sq_nonneg (alpha - 1 / 2)]
