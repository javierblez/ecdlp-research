import Mathlib.Tactic

/-!
# Monod Growth, Haldane Inhibition, Contois, Ricker Model, and Beverton-Holt

Five bioprocess-kinetics and population-dynamics theorems:
1. Monod microbial growth bounds.
2. Haldane denominator positivity.
3. Contois growth upper bound.
4. Ricker model nonnegativity and zero extinction.
5. Beverton-Holt carrying-capacity bound.
-/

namespace MonodHaldaneContoisRikerBevertonHolt

theorem monod_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu S Ks : K) (hmu : 0 < mu) (hS : 0 ≤ S) (hK : 0 < Ks) :
    0 ≤ mu * S / (Ks + S) ∧ mu * S / (Ks + S) < mu := by
  have hd : 0 < Ks + S := by linarith
  exact ⟨div_nonneg (mul_nonneg hmu.le hS) hd.le, (div_lt_iff₀ hd).mpr (by nlinarith)⟩

theorem haldane_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ks S Ki : K) (hK : 0 < Ks) (hS : 0 ≤ S) (hKi : 0 < Ki) :
    0 < Ks + S + S ^ 2 / Ki := by
  linarith [div_nonneg (sq_nonneg S) hKi.le]

theorem contois_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu S B X : K) (hmu : 0 < mu) (hS : 0 ≤ S) (hB : 0 < B) (hX : 0 < X) :
    mu * S / (B * X + S) < mu := by
  have hBX : 0 < B * X := mul_pos hB hX
  exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

theorem ricker_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (N g : K) (hN : 0 ≤ N) (hg : 0 ≤ g) : 0 ≤ N * g ∧ (0 : K) * g = 0 :=
  ⟨mul_nonneg hN hg, zero_mul g⟩

theorem bh_cap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R0 N M : K) (hR : 0 < R0) (hN : 0 ≤ N) (hM : 0 < M) :
    R0 * N / (1 + N / M) < R0 * M := by
  have hd : 0 < 1 + N / M := by linarith [div_nonneg hN hM.le]
  rw [div_lt_iff₀ hd]
  have hmul : (N / M) * M = N := div_mul_cancel₀ N hM.ne'
  nlinarith

end MonodHaldaneContoisRikerBevertonHolt
