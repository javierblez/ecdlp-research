import Mathlib.Tactic

/-!
# Coulomb Law, Ampere Law, Lorentz Force, Faraday Law, and Inverse Square

Five classical electromagnetism theorems:
1. Coulomb inverse-square decay.
2. Ampere linearity and radial decay.
3. Lorentz magnetic force zero instantaneous work.
4. Faraday induced EMF monotonicity in turns.
5. Inverse-square doubling factor 1/4.
-/

namespace CoulombAmpereLorentzFaradayInvSq

theorem coulomb_decay {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kq r1 r2 : K) (hkq : 0 < kq) (hr1 : 0 < r1) (hlt : r1 < r2) :
    kq / r2 ^ 2 < kq / r1 ^ 2 :=
  div_lt_div_of_pos_left hkq (pow_pos hr1 2) (pow_lt_pow_left₀ hlt hr1.le (by norm_num))

theorem ampere_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c I1 I2 r1 r2 : K) (hc : 0 < c) (hI : 0 < I1) (hr1 : 0 < r1) (hrr : r1 < r2) :
    c * (I1 + I2) / r1 = c * I1 / r1 + c * I2 / r1 ∧ c * I1 / r2 < c * I1 / r1 :=
  ⟨by ring, div_lt_div_of_pos_left (mul_pos hc hI) hr1 hrr⟩

theorem lorentz_zero_work {K : Type*} [CommRing K] (q vx vy vz bx by_ bz : K) :
    vx * (q * (vy * bz - vz * by_)) +
    vy * (q * (vz * bx - vx * bz)) +
    vz * (q * (vx * by_ - vy * bx)) = 0 := by
  ring

theorem faraday_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (N1 N2 dphi : K) (hlt : N1 < N2) (hp : 0 < dphi) : N1 * dphi < N2 * dphi :=
  mul_lt_mul_of_pos_right hlt hp

theorem inv_sq_double {K : Type*} [Field K] [CharZero K] (C r : K) (hr : r ≠ 0) :
    C / (2 * r) ^ 2 = (C / r ^ 2) / 4 := by
  field_simp [hr]; ring

end CoulombAmpereLorentzFaradayInvSq
