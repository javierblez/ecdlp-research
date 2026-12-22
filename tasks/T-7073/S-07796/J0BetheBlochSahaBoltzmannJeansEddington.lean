import Mathlib.Tactic

/-!
# Bethe-Bloch, Saha Equation, Boltzmann Factor, Jeans Mass, and Eddington Luminosity

Five astrophysics, plasma, and statistical-mechanics theorems:
1. Bethe-Bloch stopping power factor c * Z / b^2 increases strictly with charge Z.
2. Saha ionization ratio n2 * ne / n1 = S yields n2 * ne = S * n1.
3. Boltzmann relative weight w1 / w2 > 1 iff w2 < w1 (lower energy favored).
4. Jeans instability mass threshold M / M_J > 1 iff M_J < M.
5. Eddington luminosity c_E * M is strictly additive and strictly monotone in stellar mass M.
-/

namespace J0BetheBlochSahaBoltzmannJeansEddington

/-- Bethe-Bloch stopping factor c * Z / b^2 grows strictly with target atomic number Z. -/
theorem bethe_bloch_charge_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c Z1 Z2 b : K) (hc : 0 < c) (hZ : Z1 < Z2) (hb : b ≠ 0) :
    c * Z1 / b ^ 2 < c * Z2 / b ^ 2 :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hZ hc) (sq_pos_of_ne_zero hb)

/-- Saha ionization balance: n2 * ne / n1 = S implies n2 * ne = S * n1. -/
theorem saha_balance_id {K : Type*} [Field K] (n1 n2 ne S : K) (hn1 : n1 ≠ 0)
    (h : n2 * ne / n1 = S) :
    n2 * ne = S * n1 :=
  (div_eq_iff hn1).mp h

/-- Boltzmann factor ratio w1 / w2 > 1 iff w2 < w1 for positive partition weight w2. -/
theorem boltzmann_ratio_gt_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w1 w2 : K) (hw2 : 0 < w2) :
    1 < w1 / w2 ↔ w2 < w1 :=
  one_lt_div hw2

/-- Jeans mass gravitational collapse threshold: M > M_J iff 1 < M / M_J. -/
theorem jeans_collapse_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M MJ : K) (hMJ : 0 < MJ) :
    MJ < M ↔ 1 < M / MJ :=
  (one_lt_div hMJ).symm

/-- Eddington luminosity cE * M is linear and strictly increasing in stellar mass M. -/
theorem eddington_lum_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (cE M1 M2 : K) (hc : 0 < cE) (hlt : M1 < M2) :
    cE * (M1 + M2) = cE * M1 + cE * M2 ∧ cE * M1 < cE * M2 :=
  ⟨by ring, mul_lt_mul_of_pos_left hlt hc⟩

end J0BetheBlochSahaBoltzmannJeansEddington
