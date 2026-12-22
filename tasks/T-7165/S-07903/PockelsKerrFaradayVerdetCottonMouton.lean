import Mathlib.Tactic

/-!
# Pockels Effect, Kerr Effect, Faraday Rotation, Verdet Constant, and Cotton-Mouton

Five electro-optics and magneto-optics theorems:
1. Pockels linear electro-optic odd symmetry.
2. Kerr quadratic shift evenness and nonnegativity.
3. Faraday rotation additivity.
4. Verdet constant inversion.
5. Cotton-Mouton birefringence evenness.
-/

namespace PockelsKerrFaradayVerdetCottonMouton

theorem pockels_odd {K : Type*} [CommRing K] (r E : K) :
    r * (-E) = -(r * E) ∧ r * 0 = 0 :=
  ⟨by ring, by ring⟩

theorem kerr_even {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kk E : K) (hK : 0 ≤ Kk) : 0 ≤ Kk * E ^ 2 ∧ Kk * (-E) ^ 2 = Kk * E ^ 2 :=
  ⟨mul_nonneg hK (sq_nonneg E), by ring⟩

theorem faraday_add {K : Type*} [CommRing K] (V B L1 L2 : K) :
    V * B * (L1 + L2) = V * B * L1 + V * B * L2 := by
  ring

theorem verdet_id {K : Type*} [Field K] (V th B L : K) (hB : B ≠ 0) (hL : L ≠ 0)
    (h : V = th / (B * L)) : th = V * (B * L) := by
  rw [h, div_mul_cancel₀ _ (mul_ne_zero hB hL)]

theorem cm_even {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (C B L : K) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    0 ≤ C * B ^ 2 * L ∧ C * (-B) ^ 2 * L = C * B ^ 2 * L :=
  ⟨mul_nonneg (mul_nonneg hC (sq_nonneg B)) hL, by ring⟩

end PockelsKerrFaradayVerdetCottonMouton
