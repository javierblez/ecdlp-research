import Mathlib.Tactic

/-!
# Debye Law, Dulong-Petit, Wiedemann-Franz, Seebeck Effect, and Peltier Effect

Five solid-state and thermoelectricity theorems:
1. Debye T^3 heat-capacity law C = a * T^3 strictly increases with temperature T >= 0.
2. Dulong-Petit molar heat capacity 3 * R is strictly positive for R > 0 and linear in moles n.
3. Wiedemann-Franz ratio kappa / (sigma * T) = L implies kappa = L * sigma * T.
4. Seebeck electromotive force V = S * (T_hot - T_cold) vanishes iff T_hot = T_cold (for S != 0).
5. Peltier heat rate Q = Pi * I is linear in current I and reverses sign with current reversal.
-/

namespace J0DebyeDulongPetitWiedemannFranzSeebeckPeltier

/-- Debye cubic heat-capacity term a * T^3 strictly grows with temperature T >= 0. -/
theorem debye_cubic_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a T1 T2 : K) (ha : 0 < a) (h1 : 0 ≤ T1) (hlt : T1 < T2) :
    a * T1 ^ 3 < a * T2 ^ 3 :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt h1 (by norm_num)) ha

/-- Dulong-Petit heat capacity n * (3 * R) is additive in moles n and positive for n, R > 0. -/
theorem dulong_petit_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 R : K) (hn : 0 < n1) (hR : 0 < R) :
    (n1 + n2) * (3 * R) = n1 * (3 * R) + n2 * (3 * R) ∧ 0 < n1 * (3 * R) :=
  ⟨by ring, mul_pos hn (by linarith)⟩

/-- Wiedemann-Franz law: kappa / (sigma * T) = L gives kappa = L * sigma * T. -/
theorem wiedemann_franz_id {K : Type*} [Field K] (kap sig T L : K)
    (hsig : sig ≠ 0) (hT : T ≠ 0) (h : kap / (sig * T) = L) :
    kap = L * (sig * T) := by
  have hd : sig * T ≠ 0 := mul_ne_zero hsig hT
  exact (div_eq_iff hd).mp h

/-- Seebeck voltage S * (Th - Tc) vanishes iff Th = Tc when Seebeck coeff S != 0. -/
theorem seebeck_zero_iff {K : Type*} [CommRing K] [IsDomain K] (S Th Tc : K) (hS : S ≠ 0) :
    S * (Th - Tc) = 0 ↔ Th = Tc := by
  rw [mul_eq_zero, or_iff_right hS, sub_eq_zero]

/-- Peltier heat flux Pi * I is antisymmetric and additive in current I. -/
theorem peltier_linear {K : Type*} [CommRing K] (Pi I1 I2 : K) :
    Pi * (-I1) = -(Pi * I1) ∧ Pi * (I1 + I2) = Pi * I1 + Pi * I2 :=
  ⟨by ring, by ring⟩

end J0DebyeDulongPetitWiedemannFranzSeebeckPeltier
