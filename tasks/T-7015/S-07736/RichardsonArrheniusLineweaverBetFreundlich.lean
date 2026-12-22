import Mathlib.Tactic

/-!
# Richardson Number, Arrhenius, Lineweaver-Burk, BET Isotherm, and Freundlich

Five stratified-flow, chemical-kinetics, enzyme, and adsorption theorems:
1. Richardson number positivity iff.
2. Arrhenius pre-exponential monotonicity.
3. Lineweaver-Burk double-reciprocal identity.
4. BET linearized isotherm identity.
5. Freundlich capacity scaling monotonicity.
-/

namespace RichardsonArrheniusLineweaverBetFreundlich

theorem richardson_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (N S : K) (hS : S ≠ 0) :
    0 ≤ N ^ 2 / S ^ 2 ∧ (0 < N ^ 2 / S ^ 2 ↔ N ≠ 0) := by
  have hS2 : 0 < S ^ 2 := sq_pos_of_ne_zero hS
  refine ⟨div_nonneg (sq_nonneg N) hS2.le, ⟨?_, fun hN => div_pos (sq_pos_of_ne_zero hN) hS2⟩⟩
  intro h hN; subst hN; simp at h

theorem arrhenius_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (A1 A2 f : K) (hlt : A1 < A2) (hf : 0 < f) : A1 * f < A2 * f :=
  mul_lt_mul_of_pos_right hlt hf

theorem lineweaver_id {K : Type*} [Field K] (Vm Km S : K)
    (hV : Vm ≠ 0) (hS : S ≠ 0) (hKS : Km + S ≠ 0) :
    (Vm * S / (Km + S))⁻¹ = (Km / Vm) * S⁻¹ + Vm⁻¹ := by
  field_simp [hV, hS, hKS]

theorem bet_linear {K : Type*} [Field K] (vm c x : K) (hvm : vm ≠ 0) (hc : c ≠ 0) :
    (1 + (c - 1) * x) / (vm * c) = 1 / (vm * c) + ((c - 1) / (vm * c)) * x := by
  field_simp [hvm, hc]

theorem freundlich_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kf1 Kf2 c : K) (n : ℕ) (hlt : Kf1 < Kf2) (hc : 0 < c) :
    Kf1 * c ^ n < Kf2 * c ^ n :=
  mul_lt_mul_of_pos_right hlt (pow_pos hc n)

end RichardsonArrheniusLineweaverBetFreundlich
