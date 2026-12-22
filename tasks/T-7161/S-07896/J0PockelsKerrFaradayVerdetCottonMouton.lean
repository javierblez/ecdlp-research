import Mathlib.Tactic

/-!
# Pockels Effect, Kerr Effect, Faraday Rotation, Verdet Constant, and Cotton-Mouton

Five electro-optics and magneto-optics theorems:
1. Pockels linear electro-optic shift r * E is odd in applied field E.
2. Kerr quadratic electro-optic shift K * E^2 is even and nonnegative for K >= 0.
3. Faraday rotation angle V * B * L is strictly additive in path length L.
4. Verdet constant V = theta / (B * L) solves cleanly to theta = V * B * L.
5. Cotton-Mouton birefringence C * B^2 * L is invariant under magnetic reversal B -> -B.
-/

namespace J0PockelsKerrFaradayVerdetCottonMouton

/-- Pockels linear electro-optic retardation r * E is odd in electric field E. -/
theorem pockels_odd {K : Type*} [CommRing K] (r E : K) :
    r * (-E) = -(r * E) ∧ r * 0 = 0 :=
  ⟨by ring, by ring⟩

/-- Kerr quadratic electro-optic shift Kk * E^2 is nonnegative and even in field E. -/
theorem kerr_even_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kk E : K) (hK : 0 ≤ Kk) :
    0 ≤ Kk * E ^ 2 ∧ Kk * (-E) ^ 2 = Kk * E ^ 2 :=
  ⟨mul_nonneg hK (sq_nonneg E), by ring⟩

/-- Faraday rotation angle V * B * L is additive in optical path length L. -/
theorem faraday_rot_add {K : Type*} [CommRing K] (V B L1 L2 : K) :
    V * B * (L1 + L2) = V * B * L1 + V * B * L2 := by
  ring

/-- Verdet constant inversion: V = th / (B * L) gives th = V * B * L. -/
theorem verdet_solve {K : Type*} [Field K] (V th B L : K) (hB : B ≠ 0) (hL : L ≠ 0)
    (h : V = th / (B * L)) :
    th = V * (B * L) := by
  rw [h, div_mul_cancel₀ _ (mul_ne_zero hB hL)]

/-- Cotton-Mouton phase shift C * B^2 * L is even in B and nonnegative for C, L >= 0. -/
theorem cotton_mouton_even {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (C B L : K) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    0 ≤ C * B ^ 2 * L ∧ C * (-B) ^ 2 * L = C * B ^ 2 * L :=
  ⟨mul_nonneg (mul_nonneg hC (sq_nonneg B)) hL, by ring⟩

end J0PockelsKerrFaradayVerdetCottonMouton
