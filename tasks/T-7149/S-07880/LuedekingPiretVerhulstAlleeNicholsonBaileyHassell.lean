import Mathlib.Tactic

/-!
# Luedeking-Piret, Verhulst, Allee Effect, Nicholson-Bailey, and Hassell Model

Five fermentation-kinetics and mathematical-ecology theorems:
1. Luedeking-Piret joint linearity.
2. Verhulst logistic equilibria iff.
3. Allee positive growth band.
4. Nicholson-Bailey zero iff.
5. Hassell recruitment nonnegativity.
-/

namespace LuedekingPiretVerhulstAlleeNicholsonBaileyHassell

theorem lp_linear {K : Type*} [CommRing K] (alpha beta d1 d2 x1 x2 s : K) :
    alpha * (d1 + s * d2) + beta * (x1 + s * x2) =
      (alpha * d1 + beta * x1) + s * (alpha * d2 + beta * x2) := by
  ring

theorem verhulst_eq {K : Type*} [Field K] (r N cap : K) (hr : r ≠ 0) (hc : cap ≠ 0) :
    r * N * (1 - N / cap) = 0 ↔ N = 0 ∨ N = cap := by
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hr, sub_eq_zero, eq_comm (a := (1 : K)),
    div_eq_one_iff_eq hc]

theorem allee_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r N A cap : K) (hr : 0 < r) (hA : 0 < A) (hAN : A < N) (hNK : N < cap) :
    0 < r * N * (N - A) * (cap - N) :=
  mul_pos (mul_pos (mul_pos hr (by linarith)) (by linarith)) (by linarith)

theorem nb_zero_iff {K : Type*} [CommRing K] [IsDomain K] (c N P : K) (hc : c ≠ 0) :
    c * N * P = 0 ↔ N = 0 ∨ P = 0 := by
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hc]

theorem hassell_nn {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam N a : K) (b : ℕ) (hl : 0 ≤ lam) (hN : 0 ≤ N) (ha : 0 ≤ a) :
    0 ≤ lam * N / (1 + a * N) ^ b :=
  div_nonneg (mul_nonneg hl hN) (pow_nonneg (by nlinarith) b)

end LuedekingPiretVerhulstAlleeNicholsonBaileyHassell
