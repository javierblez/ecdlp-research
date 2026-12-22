import Mathlib.Tactic

/-!
# Lundquist Number, Elsasser Number, Brinkman Number, Bingham Plastic, and Ostwald

Five MHD, viscous-heating, and non-Newtonian rheology theorems:
1. Lundquist number L * vA / eta grows strictly with Alfven velocity vA.
2. Elsasser number sig * B^2 / (2 * rho * om) decreases strictly as rotation rate om increases.
3. Brinkman number mu * U^2 / (k * dT) grows strictly with viscosity mu.
4. Bingham plastic flow stress tau_y + mu_p * g strictly exceeds yield stress tau_y when g > 0.
5. Ostwald power-law shear stress K * g^n strictly grows with shear rate g >= 0 for n >= 1.
-/

namespace J0LundquistElsasserBrinkmanBinghamOstwald

/-- Lundquist number L * vA / eta grows strictly with Alfven speed vA. -/
theorem lundquist_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L v1 v2 eta : K) (hL : 0 < L) (hlt : v1 < v2) (heta : 0 < eta) :
    L * v1 / eta < L * v2 / eta :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hL) heta

/-- Elsasser number sig * B^2 / (2 * rho * om) strictly decreases with rotation rate om > 0. -/
theorem elsasser_rotation_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sig B rho om1 om2 : K) (hsig : 0 < sig) (hB : 0 < B) (hr : 0 < rho)
    (hom1 : 0 < om1) (hlt : om1 < om2) :
    sig * B ^ 2 / (2 * rho * om2) < sig * B ^ 2 / (2 * rho * om1) :=
  div_lt_div_of_pos_left (mul_pos hsig (pow_pos hB 2))
    (mul_pos (by linarith) hom1) (mul_lt_mul_of_pos_left hlt (by linarith))

/-- Brinkman number mu * U^2 / (k * dT) grows strictly with dynamic viscosity mu. -/
theorem brinkman_viscosity_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu1 mu2 U k dT : K) (hlt : mu1 < mu2) (hU : 0 < U) (hk : 0 < k) (hdT : 0 < dT) :
    mu1 * U ^ 2 / (k * dT) < mu2 * U ^ 2 / (k * dT) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (pow_pos hU 2)) (mul_pos hk hdT)

/-- Bingham plastic shear stress tau_y + mu_p * g > tau_y iff g > 0 (for mu_p > 0). -/
theorem bingham_yield_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (tauY muP g : K) (hmu : 0 < muP) :
    tauY < tauY + muP * g ↔ 0 < g := by
  constructor
  · intro h; nlinarith
  · intro hg; linarith [mul_pos hmu hg]

/-- Ostwald power-law fluid stress Kf * g^n strictly grows with shear rate g >= 0 for n != 0. -/
theorem ostwald_power_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kf g1 g2 : K) (n : ℕ) (hK : 0 < Kf) (h1 : 0 ≤ g1) (hlt : g1 < g2) (hn : n ≠ 0) :
    Kf * g1 ^ n < Kf * g2 ^ n :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt h1 hn) hK

end J0LundquistElsasserBrinkmanBinghamOstwald
