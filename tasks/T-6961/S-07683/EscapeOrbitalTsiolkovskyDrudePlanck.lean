import Mathlib.Tactic

/-!
# Escape Velocity, Orbital Period, Tsiolkovsky Rocket, Drude Model, and Planck Law

Five astrophysics, aerospace, and condensed-matter theorems:
1. Escape velocity squared equals twice orbital velocity squared.
2. Orbital period squared monotonicity.
3. Tsiolkovsky propellant fraction bounds in [0, 1).
4. Drude conductivity monotonicity in relaxation time.
5. Planck cubic frequency prefactor monotonicity.
-/

namespace EscapeOrbitalTsiolkovskyDrudePlanck

theorem escape_twice_orbital {K : Type*} [Field K] (G M r : K) (hr : r ≠ 0) :
    (2 * G * M) / r = 2 * ((G * M) / r) := by
  field_simp [hr]

theorem orbital_sq_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c a1 a2 : K) (hc : 0 < c) (ha1 : 0 < a1) (hlt : a1 < a2) :
    c * a1 ^ 3 < c * a2 ^ 3 :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt ha1.le (by norm_num)) hc

theorem tsiolkovsky_range {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m0 mf : K) (hmf : 0 < mf) (hle : mf ≤ m0) :
    0 ≤ (m0 - mf) / m0 ∧ (m0 - mf) / m0 < 1 :=
  ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem drude_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n e m t1 t2 : K) (hn : 0 < n) (he : e ≠ 0) (hm : 0 < m) (hlt : t1 < t2) :
    (n * e ^ 2 * t1) / m < (n * e ^ 2 * t2) / m :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (mul_pos hn (sq_pos_of_ne_zero he))) hm

theorem planck_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c n1 n2 : K) (hc : 0 < c) (hn1 : 0 < n1) (hlt : n1 < n2) :
    c * n1 ^ 3 < c * n2 ^ 3 :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hn1.le (by norm_num)) hc

end EscapeOrbitalTsiolkovskyDrudePlanck
