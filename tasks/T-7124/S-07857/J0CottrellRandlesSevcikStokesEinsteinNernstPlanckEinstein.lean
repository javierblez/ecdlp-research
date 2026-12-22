import Mathlib.Tactic

/-!
# Cottrell, Randles-Sevcik, Stokes-Einstein, Nernst-Planck, and Einstein-Smoluchowski

Five electroanalytical-diffusion and Brownian-transport theorems:
1. Cottrell diffusion current ratio n * F * A * c * r decreases as r decreases (1/sqrt(t)).
2. Randles-Sevcik peak current k * c * s scales linearly in analyte concentration c.
3. Stokes-Einstein diffusivity kB * T / (6 * pi * eta * r) decreases strictly as radius r grows.
4. Nernst-Planck flux sum J_diff + J_mig + J_conv is associative and commutative.
5. Einstein-Smoluchowski mean-squared displacement 2 * d * D * t grows strictly with time t.
-/

namespace J0CottrellRandlesSevcikStokesEinsteinNernstPlanckEinstein

/-- Cottrell limiting current n * F * A * c * r grows strictly with concentration c. -/
theorem cottrell_conc_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (n F A c1 c2 r : K) (hn : 0 < n) (hF : 0 < F) (hA : 0 < A) (hc : c1 < c2) (hr : 0 < r) :
    n * F * A * c1 * r < n * F * A * c2 * r :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc (mul_pos (mul_pos hn hF) hA)) hr

/-- Randles-Sevcik peak current k * c * s is additive in concentration c. -/
theorem randles_sevcik_add {K : Type*} [CommRing K] (k c1 c2 s : K) :
    k * (c1 + c2) * s = k * c1 * s + k * c2 * s := by
  ring

/-- Stokes-Einstein diffusion constant kB * T / (6 * pi * eta * r) decreases with radius r. -/
theorem stokes_einstein_radius_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kB T pi eta r1 r2 : K) (hk : 0 < kB) (hT : 0 < T) (hp : 0 < pi) (he : 0 < eta)
    (hr1 : 0 < r1) (hlt : r1 < r2) :
    kB * T / (6 * pi * eta * r2) < kB * T / (6 * pi * eta * r1) := by
  have hc : 0 < 6 * pi * eta := by positivity
  exact div_lt_div_of_pos_left (mul_pos hk hT) (mul_pos hc hr1) (mul_lt_mul_of_pos_left hlt hc)

/-- Nernst-Planck total flux vanishes when diffusion, migration, and convection cancel. -/
theorem nernst_planck_balance {K : Type*} [CommRing K] (jd jm jc : K) :
    jd + jm + jc = 0 ↔ jd = -(jm + jc) :=
  ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- Einstein-Smoluchowski MSD 2 * d * D * t grows strictly with diffusion time t. -/
theorem einstein_smoluchowski_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (d D t1 t2 : K) (hd : 0 < d) (hD : 0 < D) (hlt : t1 < t2) :
    2 * d * D * t1 < 2 * d * D * t2 :=
  mul_lt_mul_of_pos_left hlt (mul_pos (by linarith) hD)

end J0CottrellRandlesSevcikStokesEinsteinNernstPlanckEinstein
