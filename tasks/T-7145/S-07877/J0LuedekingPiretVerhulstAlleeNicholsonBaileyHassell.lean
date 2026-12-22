import Mathlib.Tactic

/-!
# Luedeking-Piret, Verhulst, Allee Effect, Nicholson-Bailey, and Hassell Model

Five fermentation-kinetics and mathematical-ecology theorems:
1. Luedeking-Piret product rate alpha * dX + beta * X is jointly linear in (dX, X).
2. Verhulst logistic equilibrium: r * N * (1 - N / K) = 0 iff N = 0 or N = K.
3. Allee effect cubic growth factor r * N * (N - A) * (K - N) > 0 strictly between A and K.
4. Nicholson-Bailey parasitoid update c * N * P is zero iff N = 0 or P = 0 (for c != 0).
5. Hassell competition update lam * N / (1 + a * N)^b is nonnegative for nonnegative params.
-/

namespace J0LuedekingPiretVerhulstAlleeNicholsonBaileyHassell

/-- Luedeking-Piret product formation rate alpha * dX + beta * X is linear in (dX, X). -/
theorem luedeking_piret_linear {K : Type*} [CommRing K] (alpha beta d1 d2 x1 x2 s : K) :
    alpha * (d1 + s * d2) + beta * (x1 + s * x2) =
      (alpha * d1 + beta * x1) + s * (alpha * d2 + beta * x2) := by
  ring

/-- Verhulst continuous logistic equilibria: r * N * (1 - N / cap) = 0 iff N = 0 or N = cap. -/
theorem verhulst_equilibria {K : Type*} [Field K] (r N cap : K) (hr : r ≠ 0) (hc : cap ≠ 0) :
    r * N * (1 - N / cap) = 0 ↔ N = 0 ∨ N = cap := by
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hr, sub_eq_zero, eq_comm (a := (1 : K)),
    div_eq_one_iff_eq hc]

/-- Allee strong threshold: for 0 < A < N < cap and r > 0, growth r*N*(N-A)*(cap-N) > 0. -/
theorem allee_positive_band {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r N A cap : K) (hr : 0 < r) (hA : 0 < A) (hAN : A < N) (hNK : N < cap) :
    0 < r * N * (N - A) * (cap - N) :=
  mul_pos (mul_pos (mul_pos hr (by linarith)) (by linarith)) (by linarith)

/-- Nicholson-Bailey parasitism term c * N * P vanishes iff host N = 0 or parasitoid P = 0. -/
theorem nicholson_bailey_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    (c N P : K) (hc : c ≠ 0) :
    c * N * P = 0 ↔ N = 0 ∨ P = 0 := by
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hc]

/-- Hassell contest-competition recruitment lam * N / (1 + a * N)^b >= 0. -/
theorem hassell_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam N a : K) (b : ℕ) (hl : 0 ≤ lam) (hN : 0 ≤ N) (ha : 0 ≤ a) :
    0 ≤ lam * N / (1 + a * N) ^ b :=
  div_nonneg (mul_nonneg hl hN) (pow_nonneg (by nlinarith) b)

end J0LuedekingPiretVerhulstAlleeNicholsonBaileyHassell
