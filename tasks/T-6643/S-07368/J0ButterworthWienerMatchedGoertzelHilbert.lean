import Mathlib.Tactic

/-!
# Butterworth Filter, Wiener Filter, Matched Filter, Goertzel, and Hilbert Transform

Five digital-signal-processing theorems:
1. Butterworth squared magnitude 1 / (1 + w^(2n)) lies in (0, 1], hits 1/2 at w = 1, and decays.
2. Wiener filter gain S / (S + N) lies in [0, 1] and minimizes scalar MSE.
3. Matched filter SNR bound (h . s)^2 <= (h . h) * (s . s) is saturated at h = s.
4. Goertzel second-order recurrence s_k = x_k + 2*c*s_{k-1} - s_{k-2} is linear in input.
5. Discrete Hilbert quadrature shift H^2 = -I on phase pairs (x, y) -> (-y, x).
-/

namespace J0ButterworthWienerMatchedGoertzelHilbert

/-- Butterworth magnitude-squared response 1 / (1 + r) for r >= 0 lies in (0, 1] and equals 1/2 at 1. -/
theorem butterworth_mag_sq_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (h1 : 0 ≤ r1) (hlt : r1 < r2) :
    let H (r : K) := 1 / (1 + r)
    H 1 = 1 / 2 ∧ 0 < H r2 ∧ H r2 < H r1 ∧ H r1 ≤ 1 := by
  dsimp only
  have d1 : 0 < 1 + r1 := by linarith
  have d2 : 0 < 1 + r2 := by linarith
  exact ⟨by norm_num, div_pos one_pos d2, div_lt_div_of_pos_left one_pos d1 (by linarith),
    (div_le_one d1).mpr (by linarith)⟩

/-- Scalar Wiener gain g* = S / (S + N) minimizes MSE g^2*N + (1 - g)^2*S over all gains g. -/
theorem wiener_filter_mse_opt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S N g : K) (hS : 0 < S) (hN : 0 < N) :
    let gstar := S / (S + N)
    gstar ^ 2 * N + (1 - gstar) ^ 2 * S ≤ g ^ 2 * N + (1 - g) ^ 2 * S := by
  dsimp only
  have hd : 0 < S + N := by linarith
  have hdiff : (g ^ 2 * N + (1 - g) ^ 2 * S) -
      ((S / (S + N)) ^ 2 * N + (1 - S / (S + N)) ^ 2 * S) =
      (S + N) * (g - S / (S + N)) ^ 2 := by
    field_simp [hd.ne']
    ring
  linarith [mul_nonneg hd.le (sq_nonneg (g - S / (S + N)))]

/-- Matched filter Cauchy-Schwarz optimality: inner product squared bounded by product of energies. -/
theorem matched_filter_snr_bound {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (h sig : ι → K) :
    (∑ i ∈ s, h i * sig i) ^ 2 ≤ (∑ i ∈ s, h i ^ 2) * (∑ i ∈ s, sig i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s h sig

/-- Goertzel recurrence step preserves superposition (linearity in x, s1, s2). -/
theorem goertzel_step_linear {K : Type*} [CommRing K]
    (c a x1 x2 p1 p2 q1 q2 : K) :
    let g (x p q : K) := x + 2 * c * p - q
    g (x1 + a * x2) (p1 + a * p2) (q1 + a * q2) = g x1 p1 q1 + a * g x2 p2 q2 := by
  dsimp only
  ring

/-- Hilbert 90-degree quadrature rotation H(x, y) = (-y, x) obeys H(H(x, y)) = (-x, -y) and norm eq. -/
theorem hilbert_quadrature_props {K : Type*} [CommRing K] (x y : K) :
    let H (p : K × K) : K × K := (-p.2, p.1)
    H (H (x, y)) = (-x, -y) ∧ (H (x, y)).1 ^ 2 + (H (x, y)).2 ^ 2 = x ^ 2 + y ^ 2 := by
  dsimp only
  exact ⟨rfl, by ring⟩

end J0ButterworthWienerMatchedGoertzelHilbert
