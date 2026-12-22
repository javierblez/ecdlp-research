import Mathlib.Tactic

/-!
# Coulomb Law, Ampere Law, Lorentz Force, Faraday Law, and Inverse Square

Five classical electromagnetism theorems:
1. Coulomb force magnitude k * q1 * q2 / r^2 decreases strictly with distance r > 0.
2. Ampere circular field B = mu0 * I / (2 * pi * r) is linear in current I and decays as 1 / r.
3. Lorentz magnetic force v . (v x B) = 0 performs zero mechanical work instantaneously.
4. Faraday induced EMF magnitude N * |dPhi| scales linearly with coil turns N.
5. Inverse-square energy flux P / (4 * pi * r^2) drops by factor 4 when radius doubles.
-/

namespace J0CoulombAmpereLorentzFaradayInvSq

/-- Coulomb force magnitude k * q1 * q2 / r^2 strictly decreases as separation r grows. -/
theorem coulomb_inverse_sq_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kq r1 r2 : K) (hkq : 0 < kq) (hr1 : 0 < r1) (hlt : r1 < r2) :
    kq / r2 ^ 2 < kq / r1 ^ 2 :=
  div_lt_div_of_pos_left hkq (pow_pos hr1 2) (pow_lt_pow_left₀ hlt hr1.le (by norm_num))

/-- Ampere law wire field c * I / r is linear in current I and strictly decreases with radius r. -/
theorem ampere_linear_decay {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c I1 I2 r1 r2 : K) (hc : 0 < c) (hI : 0 < I1) (hr1 : 0 < r1) (hrr : r1 < r2) :
    c * (I1 + I2) / r1 = c * I1 / r1 + c * I2 / r1 ∧
      c * I1 / r2 < c * I1 / r1 :=
  ⟨by ring, div_lt_div_of_pos_left (mul_pos hc hI) hr1 hrr⟩

/-- Lorentz magnetic force q * (v x B) is identically orthogonal to velocity v (zero work). -/
theorem lorentz_magnetic_zero_work {K : Type*} [CommRing K]
    (q vx vy vz bx by_ bz : K) :
    vx * (q * (vy * bz - vz * by_)) +
    vy * (q * (vz * bx - vx * bz)) +
    vz * (q * (vx * by_ - vy * bx)) = 0 := by
  ring

/-- Faraday induced EMF magnitude N * dphi grows strictly with coil turns N for dphi > 0. -/
theorem faraday_turns_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (N1 N2 dphi : K) (hlt : N1 < N2) (hp : 0 < dphi) :
    N1 * dphi < N2 * dphi :=
  mul_lt_mul_of_pos_right hlt hp

/-- Doubling radius divides any inverse-square flux by exactly 4. -/
theorem inverse_square_doubling {K : Type*} [Field K] [CharZero K] (C r : K) (hr : r ≠ 0) :
    C / (2 * r) ^ 2 = (C / r ^ 2) / 4 := by
  field_simp [hr]
  ring

end J0CoulombAmpereLorentzFaradayInvSq
