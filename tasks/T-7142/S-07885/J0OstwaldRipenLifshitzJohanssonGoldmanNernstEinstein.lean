import Mathlib.Tactic

/-!
# Ostwald Ripening, Lifshitz-Slyozov, Johansson-Mehl, Goldman-Hodgkin, and Nernst-Einstein

Five coarsening-kinetics, membrane-potential, and ionic-transport theorems:
1. Ostwald ripening cubic radius law r0^3 + K * t grows strictly with time t.
2. Lifshitz-Slyozov coarsening rate factor 8 * gam * D / (9 * R * T) is strictly positive.
3. Johansson-Mehl nucleation-growth factor k * t^n grows strictly with t >= 0 for n != 0.
4. Goldman-Hodgkin-Katz effective cation term P_K * K_out + P_Na * Na_out is nonnegative.
5. Nernst-Einstein relation D = mu * kB * T / q gives q * D = mu * kB * T.
-/

namespace J0OstwaldRipenLifshitzJohanssonGoldmanNernstEinstein

/-- Ostwald ripening LSW law r0^3 + Kc * t grows strictly with aging time t for Kc > 0. -/
theorem ostwald_ripening_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r0 Kc t1 t2 : K) (hK : 0 < Kc) (hlt : t1 < t2) :
    r0 ^ 3 + Kc * t1 < r0 ^ 3 + Kc * t2 := by
  nlinarith

/-- Lifshitz-Slyozov coarsening coefficient 8 * gam * D / (9 * R * T) is strictly positive. -/
theorem lifshitz_slyozov_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gam D R T : K) (hg : 0 < gam) (hD : 0 < D) (hR : 0 < R) (hT : 0 < T) :
    0 < 8 * gam * D / (9 * R * T) :=
  div_pos (mul_pos (by linarith) hD) (mul_pos (by linarith) hT)

/-- Johansson-Mehl cumulative hazard k * t^n strictly grows with time t >= 0 for n != 0. -/
theorem johansson_mehl_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (k t1 t2 : K) (n : ℕ) (hk : 0 < k) (ht1 : 0 ≤ t1) (hlt : t1 < t2) (hn : n ≠ 0) :
    k * t1 ^ n < k * t2 ^ n :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt ht1 hn) hk

/-- Goldman-Hodgkin-Katz permeability-weighted concentration sum is nonnegative. -/
theorem goldman_hodgkin_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (PK PNa PCl Ko Na Ci : K) (h1 : 0 ≤ PK) (h2 : 0 ≤ PNa) (h3 : 0 ≤ PCl)
    (h4 : 0 ≤ Ko) (h5 : 0 ≤ Na) (h6 : 0 ≤ Ci) :
    0 ≤ PK * Ko + PNa * Na + PCl * Ci :=
  add_nonneg (add_nonneg (mul_nonneg h1 h4) (mul_nonneg h2 h5)) (mul_nonneg h3 h6)

/-- Nernst-Einstein diffusivity identity: D = mu * kB * T / q implies q * D = mu * kB * T. -/
theorem nernst_einstein_id {K : Type*} [Field K] (D mu kB T q : K) (hq : q ≠ 0)
    (h : D = mu * kB * T / q) :
    q * D = mu * kB * T := by
  rw [h, mul_div_cancel₀ _ hq]

end J0OstwaldRipenLifshitzJohanssonGoldmanNernstEinstein
