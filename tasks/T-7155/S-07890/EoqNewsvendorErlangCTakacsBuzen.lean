import Mathlib.Tactic

/-!
# EOQ Model, Newsvendor, Erlang-C, Takacs, and Buzen Algorithm

Five operations-research, inventory-theory, and queueing-network theorems:
1. EOQ squared AM-GM lower bound.
2. Newsvendor critical fractile bounds.
3. Erlang-C delay probability nonnegativity.
4. Takacs load factor monotonicity.
5. Buzen convolution step dominance.
-/

namespace EoqNewsvendorErlangCTakacsBuzen

theorem eoq_sq_lb {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h Kc D Q : K) (hQ : Q ≠ 0) :
    2 * h * Kc * D ≤ (h * Q / 2 + Kc * D / Q) ^ 2 := by
  have hd : 0 ≤ (h * Q / 2 - Kc * D / Q) ^ 2 := sq_nonneg _
  have hid : (h * Q / 2 + Kc * D / Q) ^ 2 - (h * Q / 2 - Kc * D / Q) ^ 2 = 2 * h * Kc * D := by
    field_simp [hQ]
    ring
  linarith

theorem newsvendor_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cu co : K) (hu : 0 < cu) (ho : 0 < co) :
    0 < cu / (cu + co) ∧ cu / (cu + co) < 1 :=
  ⟨div_pos hu (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem erlang_c_nn {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a rho : K) (ha : 0 ≤ a) (hr0 : 0 ≤ rho) (hr1 : rho < 1) :
    0 ≤ a * rho / (1 - rho) :=
  div_nonneg (mul_nonneg ha hr0) (by linarith)

theorem takacs_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (hr1 : r1 < 1) (hr2 : r2 < 1) (hlt : r1 < r2) :
    r1 / (1 - r1) < r2 / (1 - r2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem buzen_ge {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Gp x Gl : K) (hx : 0 ≤ x) (hGl : 0 ≤ Gl) : Gp ≤ Gp + x * Gl := by
  linarith [mul_nonneg hx hGl]

end EoqNewsvendorErlangCTakacsBuzen
