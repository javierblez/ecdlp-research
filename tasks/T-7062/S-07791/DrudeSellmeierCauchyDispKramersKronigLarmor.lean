import Mathlib.Tactic

/-!
# Drude Model, Sellmeier Dispersion, Cauchy Dispersion, Kramers-Kronig, and Larmor

Five optical-dispersion and electrodynamics theorems:
1. Drude squared plasma frequency positivity.
2. Sellmeier pole positivity above resonance.
3. Cauchy normal dispersion antitonicity.
4. Kramers-Kronig denominator antisymmetry.
5. Larmor radiated power nonnegativity and parity.
-/

namespace DrudeSellmeierCauchyDispKramersKronigLarmor

theorem drude_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n e eps0 m : K) (hn : 0 < n) (he : e ≠ 0) (heps : 0 < eps0) (hm : 0 < m) :
    0 < n * e ^ 2 / (eps0 * m) :=
  div_pos (mul_pos hn (sq_pos_of_ne_zero he)) (mul_pos heps hm)

theorem sellmeier_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B lam C : K) (hB : 0 < B) (hlam : lam ≠ 0) (hres : C < lam ^ 2) :
    0 < B * lam ^ 2 / (lam ^ 2 - C) :=
  div_pos (mul_pos hB (sq_pos_of_ne_zero hlam)) (by linarith)

theorem cauchy_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B l1 l2 : K) (hB : 0 < B) (hl1 : 0 < l1) (hlt : l1 < l2) :
    A + B / l2 ^ 2 < A + B / l1 ^ 2 := by
  linarith [div_lt_div_of_pos_left hB (sq_pos_of_ne_zero hl1.ne') (by nlinarith : l1 ^ 2 < l2 ^ 2)]

theorem kk_antisymm {K : Type*} [Field K] (f w w0 : K) :
    f / (w0 ^ 2 - w ^ 2) = -(f / (w ^ 2 - w0 ^ 2)) := by
  rw [← div_neg, neg_sub]

theorem larmor_even {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c q a : K) (hc : 0 ≤ c) :
    0 ≤ c * q ^ 2 * a ^ 2 ∧ c * (-q) ^ 2 * (-a) ^ 2 = c * q ^ 2 * a ^ 2 :=
  ⟨mul_nonneg (mul_nonneg hc (sq_nonneg q)) (sq_nonneg a), by ring⟩

end DrudeSellmeierCauchyDispKramersKronigLarmor
