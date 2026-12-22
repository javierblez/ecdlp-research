import Mathlib.Tactic

/-!
# Lundquist Number, Elsasser Number, Brinkman Number, Bingham Plastic, and Ostwald

Five MHD, viscous-heating, and non-Newtonian rheology theorems:
1. Lundquist number Alfven-speed monotonicity.
2. Elsasser number rotation-rate antitonicity.
3. Brinkman number viscosity monotonicity.
4. Bingham plastic yield threshold iff.
5. Ostwald power-law shear-rate monotonicity.
-/

namespace LundquistElsasserBrinkmanBinghamOstwald

theorem lundquist_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L v1 v2 eta : K) (hL : 0 < L) (hlt : v1 < v2) (heta : 0 < eta) :
    L * v1 / eta < L * v2 / eta :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hL) heta

theorem elsasser_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sig B rho om1 om2 : K) (hsig : 0 < sig) (hB : 0 < B) (hr : 0 < rho)
    (hom1 : 0 < om1) (hlt : om1 < om2) :
    sig * B ^ 2 / (2 * rho * om2) < sig * B ^ 2 / (2 * rho * om1) :=
  div_lt_div_of_pos_left (mul_pos hsig (pow_pos hB 2))
    (mul_pos (by linarith) hom1) (mul_lt_mul_of_pos_left hlt (by linarith))

theorem brinkman_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu1 mu2 U k dT : K) (hlt : mu1 < mu2) (hU : 0 < U) (hk : 0 < k) (hdT : 0 < dT) :
    mu1 * U ^ 2 / (k * dT) < mu2 * U ^ 2 / (k * dT) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (pow_pos hU 2)) (mul_pos hk hdT)

theorem bingham_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (tauY muP g : K) (hmu : 0 < muP) : tauY < tauY + muP * g ↔ 0 < g :=
  ⟨fun h => by nlinarith, fun hg => by linarith [mul_pos hmu hg]⟩

theorem ostwald_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kf g1 g2 : K) (n : ℕ) (hK : 0 < Kf) (h1 : 0 ≤ g1) (hlt : g1 < g2) (hn : n ≠ 0) :
    Kf * g1 ^ n < Kf * g2 ^ n :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt h1 hn) hK

end LundquistElsasserBrinkmanBinghamOstwald
