import Mathlib.Tactic

/-!
# Debye Law, Dulong-Petit, Wiedemann-Franz, Seebeck Effect, and Peltier Effect

Five solid-state and thermoelectricity theorems:
1. Debye cubic heat-capacity monotonicity.
2. Dulong-Petit additivity and positivity.
3. Wiedemann-Franz conductivity identity.
4. Seebeck voltage zero iff equal temperatures.
5. Peltier heat flux antisymmetry and additivity.
-/

namespace DebyeDulongPetitWiedemannFranzSeebeckPeltier

theorem debye_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a T1 T2 : K) (ha : 0 < a) (h1 : 0 ≤ T1) (hlt : T1 < T2) :
    a * T1 ^ 3 < a * T2 ^ 3 :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt h1 (by norm_num)) ha

theorem dulong_petit_add {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 R : K) (hn : 0 < n1) (hR : 0 < R) :
    (n1 + n2) * (3 * R) = n1 * (3 * R) + n2 * (3 * R) ∧ 0 < n1 * (3 * R) :=
  ⟨by ring, mul_pos hn (by linarith)⟩

theorem wiedemann_id {K : Type*} [Field K] (kap sig T L : K)
    (hsig : sig ≠ 0) (hT : T ≠ 0) (h : kap / (sig * T) = L) :
    kap = L * (sig * T) :=
  (div_eq_iff (mul_ne_zero hsig hT)).mp h

theorem seebeck_iff {K : Type*} [CommRing K] [IsDomain K] (S Th Tc : K) (hS : S ≠ 0) :
    S * (Th - Tc) = 0 ↔ Th = Tc := by
  rw [mul_eq_zero, or_iff_right hS, sub_eq_zero]

theorem peltier_lin {K : Type*} [CommRing K] (Pi I1 I2 : K) :
    Pi * (-I1) = -(Pi * I1) ∧ Pi * (I1 + I2) = Pi * I1 + Pi * I2 :=
  ⟨by ring, by ring⟩

end DebyeDulongPetitWiedemannFranzSeebeckPeltier
