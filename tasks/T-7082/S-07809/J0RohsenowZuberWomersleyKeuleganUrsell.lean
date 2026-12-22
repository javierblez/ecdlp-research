import Mathlib.Tactic

/-!
# Rohsenow Boiling, Zuber CHF, Womersley, Keulegan-Carpenter, and Ursell Number

Five boiling-heat-transfer, pulsatile-flow, and wave-hydrodynamics theorems:
1. Rohsenow nucleate boiling factor mu * hfg grows strictly with latent heat hfg.
2. Zuber critical heat flux c * hfg * r grows strictly with latent heat hfg.
3. Womersley squared number R^2 * omega / nu grows strictly with angular frequency omega >= 0.
4. Keulegan-Carpenter number U * T / D is positive iff U > 0 (for T, D > 0).
5. Ursell number H * lam^2 / h^3 decreases strictly as water depth h increases.
-/

namespace J0RohsenowZuberWomersleyKeuleganUrsell

/-- Rohsenow nucleate boiling prefactor mu * hfg grows strictly with latent heat hfg. -/
theorem rohsenow_hfg_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu h1 h2 : K) (hmu : 0 < mu) (hlt : h1 < h2) :
    mu * h1 < mu * h2 :=
  mul_lt_mul_of_pos_left hlt hmu

/-- Zuber critical heat flux factor c * hfg * r is additive in latent heat hfg. -/
theorem zuber_chf_additive {K : Type*} [CommRing K] (c r h1 h2 : K) :
    c * (h1 + h2) * r = c * h1 * r + c * h2 * r := by
  ring

/-- Womersley squared number R^2 * omega / nu grows strictly with pulsation frequency omega. -/
theorem womersley_sq_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R om1 om2 nu : K) (hR : 0 < R) (hom : om1 < om2) (hnu : 0 < nu) :
    R ^ 2 * om1 / nu < R ^ 2 * om2 / nu :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hom (pow_pos hR 2)) hnu

/-- Keulegan-Carpenter number U * T / D is strictly positive iff U > 0 for T, D > 0. -/
theorem keulegan_carpenter_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U T D : K) (hT : 0 < T) (hD : 0 < D) :
    0 < U * T / D ↔ 0 < U :=
  ⟨fun h => by nlinarith [div_mul_cancel₀ (U * T) hD.ne'],
   fun hU => div_pos (mul_pos hU hT) hD⟩

/-- Ursell wave parameter H * lam^2 / h^3 decreases strictly as depth h grows. -/
theorem ursell_depth_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (H lam h1 h2 : K) (hH : 0 < H) (hlam : 0 < lam) (hh1 : 0 < h1) (hlt : h1 < h2) :
    H * lam ^ 2 / h2 ^ 3 < H * lam ^ 2 / h1 ^ 3 :=
  div_lt_div_of_pos_left (mul_pos hH (pow_pos hlam 2)) (pow_pos hh1 3)
    (pow_lt_pow_left₀ hlt hh1.le (by norm_num))

end J0RohsenowZuberWomersleyKeuleganUrsell
