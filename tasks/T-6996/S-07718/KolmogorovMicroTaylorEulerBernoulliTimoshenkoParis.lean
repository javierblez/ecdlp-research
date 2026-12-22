import Mathlib.Tactic

/-!
# Kolmogorov Microscale, Taylor Scale, Euler-Bernoulli, Timoshenko, and Paris Law

Five turbulence, beam-theory, and fracture-mechanics theorems:
1. Kolmogorov dissipation length-scale identity.
2. Taylor microscale squared positivity.
3. Euler-Bernoulli bending moment linearity.
4. Timoshenko deflection exceeds Euler-Bernoulli deflection.
5. Paris fatigue crack growth monotonicity.
-/

namespace KolmogorovMicroTaylorEulerBernoulliTimoshenkoParis

theorem kolmogorov_id {K : Type*} [Field K] (eta nu eps : K) (heps : eps ≠ 0)
    (h : eta ^ 4 = nu ^ 3 / eps) : eps * eta ^ 4 = nu ^ 3 := by
  rw [h]; field_simp [heps]

theorem taylor_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (nu u2 eps : K) (hnu : 0 < nu) (hu : 0 < u2) (heps : 0 < eps) :
    0 < 15 * nu * u2 / eps :=
  div_pos (by positivity) heps

theorem euler_bernoulli_lin {K : Type*} [CommRing K] (E I k1 k2 a : K) :
    E * I * (k1 + a * k2) = E * I * k1 + a * (E * I * k2) := by
  ring

theorem timoshenko_gt_eb {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (wEB F L kap G A : K)
    (hF : 0 < F) (hL : 0 < L) (hkap : 0 < kap) (hG : 0 < G) (hA : 0 < A) :
    wEB < wEB + F * L / (kap * G * A) := by
  linarith [div_pos (mul_pos hF hL) (by positivity : (0 : K) < kap * G * A)]

theorem paris_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (C dK1 dK2 : K) (m : ℕ) (hC : 0 < C) (h1 : 0 ≤ dK1) (hlt : dK1 < dK2) (hm : m ≠ 0) :
    C * dK1 ^ m < C * dK2 ^ m :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt h1 hm) hC

end KolmogorovMicroTaylorEulerBernoulliTimoshenkoParis
