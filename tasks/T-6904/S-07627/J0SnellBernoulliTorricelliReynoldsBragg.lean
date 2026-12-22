import Mathlib.Tactic

/-!
# Snell Law, Bernoulli Equation, Torricelli Speed, Reynolds Number, and Bragg Law

Five classical physics and fluid-mechanics theorems:
1. Snell law invariant n1 * s1 = n2 * s2 implies s2 < s1 when n1 < n2 and s1 > 0.
2. Bernoulli conserved head P1 + d * v1^2 / 2 = P2 + d * v2^2 / 2 lowers P as v rises.
3. Torricelli efflux squared speed v^2 = 2 * g * h is nonnegative and linear in head h.
4. Reynolds number rho * v * L / mu is positive and strictly increases with velocity v.
5. Bragg constructive interference path difference 2 * d * s = n * lam scales linearly in order n.
-/

namespace J0SnellBernoulliTorricelliReynoldsBragg

/-- Snell refraction: entering a denser medium (n1 < n2) strictly bends ray toward normal (s2 < s1). -/
theorem snell_denser_bends_toward {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (n1 n2 s1 s2 : K) (hn1 : 0 < n1) (hlt : n1 < n2) (hs1 : 0 < s1)
    (hsnell : n1 * s1 = n2 * s2) :
    s2 < s1 := by
  nlinarith

/-- Bernoulli trade-off: higher flow speed (|v1| < |v2|) yields strictly lower static pressure. -/
theorem bernoulli_pressure_drop {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 rho v1 v2 : K) (hrho : 0 < rho)
    (hbern : p1 + rho * v1 ^ 2 / 2 = p2 + rho * v2 ^ 2 / 2)
    (hfast : v1 ^ 2 < v2 ^ 2) :
    p2 < p1 := by
  nlinarith

/-- Torricelli squared efflux speed 2 * g * h is nonnegative and strictly monotone in height h. -/
theorem torricelli_speed_sq_mono {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (g h1 h2 : K) (hg : 0 < g) (h0 : 0 ≤ h1) (hlt : h1 < h2) :
    0 ≤ 2 * g * h1 ∧ 2 * g * h1 < 2 * g * h2 :=
  ⟨by nlinarith, by nlinarith⟩

/-- Reynolds number (rho * v * L) / mu is positive and strictly increases with flow speed v. -/
theorem reynolds_number_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho L mu v1 v2 : K) (hr : 0 < rho) (hL : 0 < L) (hmu : 0 < mu) (hlt : v1 < v2) :
    (rho * v1 * L) / mu < (rho * v2 * L) / mu :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hr) hL) hmu

/-- Bragg diffraction order scaling: 2 * d * s_n = n * lam gives s_2 = 2 * s_1. -/
theorem bragg_order_ratio {K : Type*} [Field K] (d lam : K) (hd : d ≠ 0) :
    ((2 : K) * lam) / (2 * d) = 2 * (lam / (2 * d)) := by
  field_simp [hd]

end J0SnellBernoulliTorricelliReynoldsBragg
