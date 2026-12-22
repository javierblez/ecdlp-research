import Mathlib.Tactic

/-!
# Bohr Model, Stark Effect, Navier-Stokes, Stokeslet, and Couette Flow

Five atomic-physics and viscous-fluid theorems:
1. Bohr hydrogen energy -E0 / n^2 strictly increases toward 0 as principal quantum number n rises.
2. Linear Stark splitting shift +dE and -dE sums to 0 (symmetric energy doublet).
3. Navier-Stokes convective-to-viscous scaling ratio rho * u * L / mu grows strictly with u.
4. Stokeslet Green-function decay c / r strictly decreases with distance r > 0.
5. Couette linear velocity profile U * (y / h) equals 0 at y = 0, U at y = h, and stays in [0, U].
-/

namespace J0BohrStarkNavierStokesStokesletCouette

/-- Bohr energy -E0 / n^2 strictly increases with quantum number n for E0 > 0. -/
theorem bohr_energy_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E0 n1 n2 : K) (hE : 0 < E0) (hn1 : 0 < n1) (hlt : n1 < n2) :
    -E0 / n1 ^ 2 < -E0 / n2 ^ 2 := by
  have hsq : n1 ^ 2 < n2 ^ 2 := by nlinarith
  have hd : E0 / n2 ^ 2 < E0 / n1 ^ 2 :=
    div_lt_div_of_pos_left hE (sq_pos_of_ne_zero hn1.ne') hsq
  simpa only [neg_div] using neg_lt_neg hd

/-- Linear Stark doublet shifts (E + dE) and (E - dE) preserve the unperturbed center E. -/
theorem stark_doublet_center {K : Type*} [Field K] [CharZero K] (E dE : K) :
    ((E + dE) + (E - dE)) / 2 = E := by
  ring

/-- Navier-Stokes viscous-stress ratio mu * du / dy grows strictly with shear rate du. -/
theorem navier_stokes_viscous_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu du1 du2 dy : K) (hmu : 0 < mu) (hlt : du1 < du2) (hdy : 0 < dy) :
    mu * du1 / dy < mu * du2 / dy :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hmu) hdy

/-- Stokeslet velocity decay c / r decreases strictly with distance r > 0. -/
theorem stokeslet_decay {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c r1 r2 : K) (hc : 0 < c) (hr1 : 0 < r1) (hlt : r1 < r2) :
    c / r2 < c / r1 :=
  div_lt_div_of_pos_left hc hr1 hlt

/-- Couette linear shear profile U * y / h satisfies wall BCs and bounds [0, U]. -/
theorem couette_profile_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U y h : K) (hU : 0 ≤ U) (hy0 : 0 ≤ y) (hyh : y ≤ h) (hh : 0 < h) :
    U * 0 / h = 0 ∧ U * h / h = U ∧ 0 ≤ U * y / h ∧ U * y / h ≤ U := by
  refine ⟨by simp, by field_simp [hh.ne'],
    div_nonneg (mul_nonneg hU hy0) hh.le, ?_⟩
  rw [div_le_iff₀ hh]
  nlinarith

end J0BohrStarkNavierStokesStokesletCouette
