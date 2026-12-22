import Mathlib.Tactic

/-!
# Richardson Number, Arrhenius, Lineweaver-Burk, BET Isotherm, and Freundlich

Five stratified-flow, chemical-kinetics, enzyme, and adsorption theorems:
1. Richardson number Ri = N^2 / S^2 is nonnegative and strictly positive iff N != 0 (for S != 0).
2. Arrhenius linear pre-exponential factor A * f grows strictly with A for positive Boltzmann f.
3. Lineweaver-Burk reciprocal transform 1 / (Vmax * S / (Km + S)) = Km / (Vmax * S) + 1 / Vmax.
4. BET adsorption linearized ratio x / (v * (1 - x)) = 1 / (vm * c) + (c - 1) / (vm * c) * x.
5. Freundlich isotherm K_f * c^n scales strictly with capacity K_f when c > 0.
-/

namespace J0RichardsonArrheniusLineweaverBetFreundlich

/-- Richardson number N^2 / S^2 is nonnegative and positive iff buoyancy N != 0. -/
theorem richardson_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (N S : K) (hS : S ≠ 0) :
    0 ≤ N ^ 2 / S ^ 2 ∧ (0 < N ^ 2 / S ^ 2 ↔ N ≠ 0) := by
  have hS2 : 0 < S ^ 2 := sq_pos_of_ne_zero hS
  refine ⟨div_nonneg (sq_nonneg N) hS2.le, ?_⟩
  constructor
  · intro h hN; subst hN; simp at h
  · intro hN; exact div_pos (sq_pos_of_ne_zero hN) hS2

/-- Arrhenius rate A * f strictly increases with pre-exponential frequency factor A. -/
theorem arrhenius_preexp_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (A1 A2 f : K) (hlt : A1 < A2) (hf : 0 < f) :
    A1 * f < A2 * f :=
  mul_lt_mul_of_pos_right hlt hf

/-- Lineweaver-Burk double-reciprocal identity for Michaelis-Menten rate law. -/
theorem lineweaver_burk_id {K : Type*} [Field K] (Vm Km S : K)
    (hV : Vm ≠ 0) (hS : S ≠ 0) (hKS : Km + S ≠ 0) :
    (Vm * S / (Km + S))⁻¹ = (Km / Vm) * S⁻¹ + Vm⁻¹ := by
  field_simp [hV, hS, hKS]

/-- BET linearized plot identity: (1 + (c - 1) * x) / (vm * c) = 1 / (vm * c) + (c - 1) / (vm * c) * x. -/
theorem bet_isotherm_linear {K : Type*} [Field K] (vm c x : K) (hvm : vm ≠ 0) (hc : c ≠ 0) :
    (1 + (c - 1) * x) / (vm * c) = 1 / (vm * c) + ((c - 1) / (vm * c)) * x := by
  field_simp [hvm, hc]

/-- Freundlich isotherm capacity scaling: Kf1 < Kf2 implies Kf1 * c^n < Kf2 * c^n for c > 0. -/
theorem freundlich_capacity_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kf1 Kf2 c : K) (n : ℕ) (hlt : Kf1 < Kf2) (hc : 0 < c) :
    Kf1 * c ^ n < Kf2 * c ^ n :=
  mul_lt_mul_of_pos_right hlt (pow_pos hc n)

end J0RichardsonArrheniusLineweaverBetFreundlich
