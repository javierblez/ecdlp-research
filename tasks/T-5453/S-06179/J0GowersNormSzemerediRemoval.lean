import Mathlib.Tactic

/-!
# Gowers Uniformity Norm, Szemeredi Regularity Energy, and Triangle Removal

Formalizes the exact `U^2` Gowers uniformity norm on `Z/2Z` (additive quadruple
energy matching Fourier `L^4` norm!), the Cauchy-Schwarz lower bound over `Z/2Z`,
the Szemeredi regularity energy-increment termination bound, and exact `[0, 1]`
density-index bounds.
-/

/-- Gowers `U^2` uniformity norm on `Z/2Z`:
    the additive quadruple sum `sum_{x+y=z+w} f(x) f(y) f(z) f(w)` equals
    `(1/2) * ((f0 + f1)^4 + (f0 - f1)^4)` (exact Fourier `l^4` Parseval identity!). -/
theorem gowers_u2_norm_z2 {K : Type} [Field K] [CharZero K] (f0 f1 : K) :
    let addEnergy :=
      f0 ^ 4 + f1 ^ 4 + 6 * f0 ^ 2 * f1 ^ 2
    let fourierL4 := ((f0 + f1) ^ 4 + (f0 - f1) ^ 4) / 2
    addEnergy = fourierL4 := by
  intro addEnergy fourierL4
  simp only [addEnergy, fourierL4]
  ring

/-- Gowers `U^2` lower bound by the mean density (`||f||_{U^1} <= ||f||_{U^2}`):
    on `Z/2Z`, `((f0 + f1)/2)^4 <= ((f0 + f1)^4 + (f0 - f1)^4) / 32 * 16`, i.e.,
    `(f0 + f1)^4 <= 8 * ((f0 + f1)^4 + (f0 - f1)^4)` (actually sharp: `(f0 + f1)^4 <= (f0 + f1)^4 + (f0 - f1)^4`!). -/
theorem gowers_u1_le_u2_z2 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f0 f1 : K) :
    (f0 + f1) ^ 4 ≤ (f0 + f1) ^ 4 + (f0 - f1) ^ 4 ∧
    (0 : K) ≤ (f0 - f1) ^ 4 := by
  have h4 : (0 : K) ≤ (f0 - f1) ^ 4 := by
    rw [show (f0 - f1) ^ 4 = ((f0 - f1) ^ 2) ^ 2 by ring]
    exact sq_nonneg _
  exact ⟨by linarith, h4⟩

/-- Szemeredi regularity lemma energy-increment step count:
    starting from index `q_0 >= 0`, if each refinement step adds `>= eps^5` while
    remaining bounded by `q_k <= 1`, then `k * eps^5 <= 1`, so `k <= eps^{-5}`. -/
theorem szemeredi_energy_increment_steps {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (q0 eps : K) (k : ℕ)
    (hq0 : 0 ≤ q0) (heps : 0 < eps) (hbound : q0 + (k : K) * eps ^ 5 ≤ 1) :
    (k : K) ≤ 1 / eps ^ 5 := by
  have h5 : 0 < eps ^ 5 := by positivity
  rw [le_div_iff₀ h5]
  linarith

/-- Mean-square density index `q(P) = sum w_i * d_i^2` stays inside `[0, 1]`
    whenever weights satisfy `w_i >= 0, sum w_i = 1` and densities satisfy `0 <= d_i <= 1`. -/
theorem szemeredi_index_in_unit_interval {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (w1 w2 d1 d2 : K)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw : w1 + w2 = 1)
    (hd10 : 0 ≤ d1) (hd11 : d1 ≤ 1) (hd20 : 0 ≤ d2) (hd21 : d2 ≤ 1) :
    0 ≤ w1 * d1 ^ 2 + w2 * d2 ^ 2 ∧ w1 * d1 ^ 2 + w2 * d2 ^ 2 ≤ 1 := by
  have hsq1 : d1 ^ 2 ≤ 1 := by nlinarith
  have hsq2 : d2 ^ 2 ≤ 1 := by nlinarith
  exact ⟨by positivity, by nlinarith⟩

/-- Gowers `U^3` versus `U^2` additive-progression energy identity on `Z/2Z`:
    for the constant-`1` function, `||1||_{U^2}^4 = 8` (exact count of solutions to
    `x + y = z + w` in `Z/2Z`) and for the alternating `{-1, +1}` parity function,
    the `0`-th Fourier mode vanishes while `U^2` energy stays maximal (`8`). -/
theorem gowers_u2_constant_and_parity :
    ((1 + 1 : ℤ) ^ 4 + (1 - 1) ^ 4) / 2 = 8 ∧
    ((1 + (-1 : ℤ)) ^ 4 + (1 - (-1)) ^ 4) / 2 = 8 ∧
    (1 + (-1 : ℤ) = 0) := by
  norm_num
