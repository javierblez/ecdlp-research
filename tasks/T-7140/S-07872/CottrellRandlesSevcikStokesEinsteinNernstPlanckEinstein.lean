import Mathlib.Tactic

/-!
# Cottrell, Randles-Sevcik, Stokes-Einstein, Nernst-Planck, and Einstein-Smoluchowski

Five electroanalytical-diffusion and Brownian-transport theorems:
1. Cottrell current concentration monotonicity.
2. Randles-Sevcik peak current additivity.
3. Stokes-Einstein diffusivity radius antitonicity.
4. Nernst-Planck total flux balance iff.
5. Einstein-Smoluchowski MSD time monotonicity.
-/

namespace CottrellRandlesSevcikStokesEinsteinNernstPlanckEinstein

theorem cottrell_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (n F A c1 c2 r : K) (hn : 0 < n) (hF : 0 < F) (hA : 0 < A) (hc : c1 < c2) (hr : 0 < r) :
    n * F * A * c1 * r < n * F * A * c2 * r :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc (mul_pos (mul_pos hn hF) hA)) hr

theorem rs_add {K : Type*} [CommRing K] (k c1 c2 s : K) :
    k * (c1 + c2) * s = k * c1 * s + k * c2 * s := by
  ring

theorem se_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kB T pi eta r1 r2 : K) (hk : 0 < kB) (hT : 0 < T) (hp : 0 < pi) (he : 0 < eta)
    (hr1 : 0 < r1) (hlt : r1 < r2) :
    kB * T / (6 * pi * eta * r2) < kB * T / (6 * pi * eta * r1) := by
  have hc : 0 < 6 * pi * eta := by positivity
  exact div_lt_div_of_pos_left (mul_pos hk hT) (mul_pos hc hr1) (mul_lt_mul_of_pos_left hlt hc)

theorem np_balance {K : Type*} [CommRing K] (jd jm jc : K) :
    jd + jm + jc = 0 ↔ jd = -(jm + jc) :=
  ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

theorem es_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (d D t1 t2 : K) (hd : 0 < d) (hD : 0 < D) (hlt : t1 < t2) :
    2 * d * D * t1 < 2 * d * D * t2 :=
  mul_lt_mul_of_pos_left hlt (mul_pos (by linarith) hD)

end CottrellRandlesSevcikStokesEinsteinNernstPlanckEinstein
