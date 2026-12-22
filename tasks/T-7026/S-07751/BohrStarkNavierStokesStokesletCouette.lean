import Mathlib.Tactic

/-!
# Bohr Model, Stark Effect, Navier-Stokes, Stokeslet, and Couette Flow

Five atomic-physics and viscous-fluid theorems:
1. Bohr hydrogen energy level monotonicity.
2. Stark linear doublet center preservation.
3. Navier-Stokes viscous stress monotonicity.
4. Stokeslet velocity decay antitonicity.
5. Couette linear profile boundary conditions and bounds.
-/

namespace BohrStarkNavierStokesStokesletCouette

theorem bohr_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E0 n1 n2 : K) (hE : 0 < E0) (hn1 : 0 < n1) (hlt : n1 < n2) :
    -E0 / n1 ^ 2 < -E0 / n2 ^ 2 := by
  have hd : E0 / n2 ^ 2 < E0 / n1 ^ 2 :=
    div_lt_div_of_pos_left hE (sq_pos_of_ne_zero hn1.ne') (by nlinarith)
  simpa only [neg_div] using neg_lt_neg hd

theorem stark_center {K : Type*} [Field K] [CharZero K] (E dE : K) :
    ((E + dE) + (E - dE)) / 2 = E := by
  ring

theorem ns_viscous_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu du1 du2 dy : K) (hmu : 0 < mu) (hlt : du1 < du2) (hdy : 0 < dy) :
    mu * du1 / dy < mu * du2 / dy :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hmu) hdy

theorem stokeslet_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c r1 r2 : K) (hc : 0 < c) (hr1 : 0 < r1) (hlt : r1 < r2) :
    c / r2 < c / r1 :=
  div_lt_div_of_pos_left hc hr1 hlt

theorem couette_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U y h : K) (hU : 0 ≤ U) (hy0 : 0 ≤ y) (hyh : y ≤ h) (hh : 0 < h) :
    U * 0 / h = 0 ∧ U * h / h = U ∧ 0 ≤ U * y / h ∧ U * y / h ≤ U := by
  refine ⟨by simp, by field_simp [hh.ne'],
    div_nonneg (mul_nonneg hU hy0) hh.le, (div_le_iff₀ hh).mpr (by nlinarith)⟩

end BohrStarkNavierStokesStokesletCouette
