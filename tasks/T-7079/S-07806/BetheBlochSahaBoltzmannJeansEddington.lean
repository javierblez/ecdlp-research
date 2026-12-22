import Mathlib.Tactic

/-!
# Bethe-Bloch, Saha Equation, Boltzmann Factor, Jeans Mass, and Eddington Luminosity

Five astrophysics, plasma, and statistical-mechanics theorems:
1. Bethe-Bloch stopping power charge monotonicity.
2. Saha ionization balance identity.
3. Boltzmann factor ratio threshold.
4. Jeans instability collapse threshold.
5. Eddington luminosity additivity and monotonicity.
-/

namespace BetheBlochSahaBoltzmannJeansEddington

theorem bethe_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c Z1 Z2 b : K) (hc : 0 < c) (hZ : Z1 < Z2) (hb : b ≠ 0) :
    c * Z1 / b ^ 2 < c * Z2 / b ^ 2 :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hZ hc) (sq_pos_of_ne_zero hb)

theorem saha_id {K : Type*} [Field K] (n1 n2 ne S : K) (hn1 : n1 ≠ 0)
    (h : n2 * ne / n1 = S) : n2 * ne = S * n1 :=
  (div_eq_iff hn1).mp h

theorem boltzmann_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w1 w2 : K) (hw2 : 0 < w2) : 1 < w1 / w2 ↔ w2 < w1 :=
  one_lt_div hw2

theorem jeans_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M MJ : K) (hMJ : 0 < MJ) : MJ < M ↔ 1 < M / MJ :=
  (one_lt_div hMJ).symm

theorem eddington_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (cE M1 M2 : K) (hc : 0 < cE) (hlt : M1 < M2) :
    cE * (M1 + M2) = cE * M1 + cE * M2 ∧ cE * M1 < cE * M2 :=
  ⟨by ring, mul_lt_mul_of_pos_left hlt hc⟩

end BetheBlochSahaBoltzmannJeansEddington
