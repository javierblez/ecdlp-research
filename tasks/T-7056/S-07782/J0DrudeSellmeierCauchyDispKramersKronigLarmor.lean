import Mathlib.Tactic

/-!
# Drude Model, Sellmeier Dispersion, Cauchy Dispersion, Kramers-Kronig, and Larmor

Five optical-dispersion and electrodynamics theorems:
1. Drude squared plasma frequency n * e^2 / (eps0 * m) is strictly positive for n, e > 0.
2. Sellmeier single-pole term B * lam^2 / (lam^2 - C) is strictly positive for lam^2 > C.
3. Cauchy dispersion A + B / lam^2 strictly decreases as wavelength lam grows (normal dispersion).
4. Kramers-Kronig symmetric kernel weight f(w) / (w^2 - w0^2) is odd under frequency swap.
5. Larmor radiated power c * q^2 * a^2 is nonnegative and even in both charge q and accel a.
-/

namespace J0DrudeSellmeierCauchyDispKramersKronigLarmor

/-- Drude squared plasma frequency n * e^2 / (eps0 * m) > 0 for positive density and nonzero charge. -/
theorem drude_plasma_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n e eps0 m : K) (hn : 0 < n) (he : e ≠ 0) (heps : 0 < eps0) (hm : 0 < m) :
    0 < n * e ^ 2 / (eps0 * m) :=
  div_pos (mul_pos hn (sq_pos_of_ne_zero he)) (mul_pos heps hm)

/-- Sellmeier pole contribution B * lam^2 / (lam^2 - C) > 0 above resonance C < lam^2. -/
theorem sellmeier_term_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B lam C : K) (hB : 0 < B) (hlam : lam ≠ 0) (hres : C < lam ^ 2) :
    0 < B * lam ^ 2 / (lam ^ 2 - C) :=
  div_pos (mul_pos hB (sq_pos_of_ne_zero hlam)) (by linarith)

/-- Cauchy normal dispersion A + B / lam^2 strictly decreases with wavelength lam > 0. -/
theorem cauchy_dispersion_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B l1 l2 : K) (hB : 0 < B) (hl1 : 0 < l1) (hlt : l1 < l2) :
    A + B / l2 ^ 2 < A + B / l1 ^ 2 := by
  have hd : B / l2 ^ 2 < B / l1 ^ 2 :=
    div_lt_div_of_pos_left hB (sq_pos_of_ne_zero hl1.ne') (by nlinarith)
  linarith

/-- Kramers-Kronig denominator w^2 - w0^2 is antisymmetric under exchanging w and w0. -/
theorem kramers_kronig_antisymm {K : Type*} [Field K] (f w w0 : K) :
    f / (w0 ^ 2 - w ^ 2) = -(f / (w ^ 2 - w0 ^ 2)) := by
  rw [← div_neg, neg_sub]

/-- Larmor radiated power c * q^2 * a^2 >= 0 is invariant under sign flips of q and a. -/
theorem larmor_power_even_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c q a : K) (hc : 0 ≤ c) :
    0 ≤ c * q ^ 2 * a ^ 2 ∧ c * (-q) ^ 2 * (-a) ^ 2 = c * q ^ 2 * a ^ 2 :=
  ⟨mul_nonneg (mul_nonneg hc (sq_nonneg q)) (sq_nonneg a), by ring⟩

end J0DrudeSellmeierCauchyDispKramersKronigLarmor
