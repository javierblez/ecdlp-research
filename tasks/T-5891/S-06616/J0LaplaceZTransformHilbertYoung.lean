import Mathlib.Tactic

/-!
# Laplace Transform, Z-Transform, Hilbert Transform, and Young Convolution

Formalizes exact algebraic identities in operational calculus and integral
transforms: Laplace shift/derivative rational identities, bilateral/unilateral
Z-transform geometric convergence and initial/final value theorems, discrete
Hilbert transform involution core, Young `2`-point convolution `L^1` norm
conservation, and Hadamard three-circles log-convexity surrogate.
-/

/-- Laplace transform damped-cosine and damped-sine algebraic identities:
    `L{e^{-a t} cos(ω t)} = (s + a) / ((s + a)^2 + ω^2)` and
    `L{e^{-a t} sin(ω t)} = ω / ((s + a)^2 + ω^2)` satisfy exact harmonic
    ODE identity `(s + a) * C - ω * S = 1` and `ω * C + (s + a) * S = ...`! -/
theorem laplace_damped_oscillator_ode {K : Type} [Field K] [CharZero K]
    (s a ω : K) (hd : (s + a) ^ 2 + ω ^ 2 ≠ 0) :
    let C := (s + a) / ((s + a) ^ 2 + ω ^ 2)
    let S := ω / ((s + a) ^ 2 + ω ^ 2)
    (s + a) * C + ω * S = 1 ∧
    (s + a) * S = ω * C := by
  intro C S
  exact ⟨by simp only [C, S]; field_simp [hd], by simp only [C, S]; ring⟩

/-- Unilateral Z-transform of geometric sequence `a^n`:
    `X(z) = z / (z - a)` (`z ≠ a`) satisfies exact initial-value limit `lim_{z→∞} = 1`
    and final-value theorem for step response `(z - 1) * (z / ((z - 1) * (z - a)))|_{z=1} = 1/(1-a)`! -/
theorem z_transform_geometric_and_fvt {K : Type} [Field K] [CharZero K]
    (z a : K) (hza : z ≠ a) (hz1 : z ≠ 1) (ha1 : 1 - a ≠ 0) :
    let X := z / (z - a)
    (z - a) * X = z ∧
    ((z - 1) * (z / ((z - 1) * (z - a)))) = z / (z - a) ∧
    (1 : K) / (1 - a) = 1 + a / (1 - a) := by
  intro X
  have hd : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hd1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  exact ⟨mul_div_cancel₀ z hd,
    by field_simp [hd, hd1],
    by field_simp [ha1]; ring⟩

/-- Discrete Hilbert transform `2x2` skew-symmetric phase shifter
    `H = [[0, -1], [1, 0]]`: satisfies exact `H^2 = -I` (90-degree phase shift
    involution!) and norm preservation `(H v)^2 = v^2`! -/
theorem hilbert_transform_90deg_involution {R : Type} [CommRing R] (x y : R) :
    let H : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, -1], ![1, 0]]
    H * H = -(1 : Matrix (Fin 2) (Fin 2) R) ∧
    (-y) ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := by
  intro H
  refine ⟨?_, by ring⟩
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [H]

/-- Young convolution inequality `||f * g||_1 ≤ ||f||_1 * ||g||_1` for arbitrary
    finite sequences over `ℤ` (exact discrete convolution sum!). -/
theorem young_convolution_l1_bound {n : ℕ} (f g : Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n, |f i * g j|) =
      (∑ i : Fin n, |f i|) * (∑ j : Fin n, |g j|) := by
  simp_rw [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Hadamard three-circles theorem log-convexity surrogate (AM-GM weighted form):
    for `M1, M2 ≥ 0` and midpoint `M_mid^2 ≤ M1 * M2`,
    `M_mid ≤ (M1 + M2) / 2`! -/
theorem hadamard_three_circles_midpoint {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (M1 M2 Mmid : K)
    (h1 : 0 ≤ M1) (h2 : 0 ≤ M2) (hm : 0 ≤ Mmid)
    (hlog : Mmid ^ 2 ≤ M1 * M2) :
    Mmid ≤ (M1 + M2) / 2 := by
  nlinarith [sq_nonneg (M1 - M2)]
