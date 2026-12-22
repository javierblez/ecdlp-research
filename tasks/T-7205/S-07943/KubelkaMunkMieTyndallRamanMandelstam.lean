import Mathlib.Tactic

/-!
# Kubelka-Munk, Mie Scattering, Tyndall Effect, Raman Shift, and Mandelstam

Five reflectance-optics, scattering, spectroscopy, and relativistic-kinematics theorems:
1. Kubelka-Munk remission function zero iff.
2. Mie scattering size parameter monotonicity.
3. Tyndall inverse-fourth scattering antitonicity.
4. Raman Stokes shift positivity iff.
5. Mandelstam invariant solution for u.
-/

namespace KubelkaMunkMieTyndallRamanMandelstam

theorem km_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R : K) (hR : 0 < R) :
    0 ≤ (1 - R) ^ 2 / (2 * R) ∧ ((1 - R) ^ 2 / (2 * R) = 0 ↔ R = 1) := by
  have hd : 0 < 2 * R := by linarith
  refine ⟨div_nonneg (sq_nonneg _) hd.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hd.ne', sq_eq_zero_iff, sub_eq_zero, eq_comm]

theorem mie_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (pi a1 a2 lam : K) (hp : 0 < pi) (ha : a1 < a2) (hl : 0 < lam) :
    2 * pi * a1 / lam < 2 * pi * a2 / lam :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ha (by linarith)) hl

theorem tyndall_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c l1 l2 : K) (hc : 0 < c) (hl1 : 0 < l1) (hlt : l1 < l2) :
    c / l2 ^ 4 < c / l1 ^ 4 :=
  div_lt_div_of_pos_left hc (pow_pos hl1 4) (pow_lt_pow_left₀ hlt hl1.le (by norm_num))

theorem raman_stokes_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (l0 ls : K) (h0 : 0 < l0) (hs : 0 < ls) :
    0 < 1 / l0 - 1 / ls ↔ l0 < ls := by
  rw [sub_pos]
  constructor
  · intro h; linarith [(div_lt_div_iff₀ hs h0).mp h]
  · intro h; exact (div_lt_div_iff₀ hs h0).mpr (by linarith)

theorem mandelstam_u {K : Type*} [CommRing K] (s t u M4 : K) :
    s + t + u = M4 ↔ u = M4 - s - t :=
  ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

end KubelkaMunkMieTyndallRamanMandelstam
