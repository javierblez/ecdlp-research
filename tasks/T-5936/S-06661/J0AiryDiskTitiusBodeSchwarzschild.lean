import Mathlib.Tactic

/-!
# Titius-Bode Law, Schwarzschild Radius, Runge-Lenz Vector, and Erlang Loss

Five astrophysics, celestial-mechanics, and teletraffic theorems:
1. Titius-Bode geometric scaling law a_{n+1} - a_0 = 2 * (a_n - a_0).
2. Schwarzschild radius scaling linearity r_s = 2*G*M/c^2 and escape velocity identity v^2 = c^2.
3. Laplace-Runge-Lenz eccentricity vector orthogonality to angular momentum in 3D.
4. Erlang-B blocking probability monotonicity for single-server queue B(1, a) = a / (1 + a).
5. Airy disk angular resolution inverse scaling theta = 1.22 * lambda / D.
-/

namespace J0AiryDiskTitiusBodeSchwarzschild

/-- Titius-Bode sequence satisfies exact doubling of the geometric offset from 0.4 AU. -/
theorem titius_bode_geometric_offset {K : Type*} [Field K] (a0 d : K) (n : ℕ) :
    let tb (k : ℕ) := a0 + d * (2 : K) ^ k
    tb (n + 1) - a0 = 2 * (tb n - a0) ∧ tb 0 = a0 + d := by
  dsimp only
  rw [pow_succ, pow_zero]
  constructor <;> ring

/-- Schwarzschild radius r_s = 2*G*M/c^2 gives exact escape-speed equality 2*G*M/r_s = c^2. -/
theorem schwarzschild_escape_speed {K : Type*} [Field K]
    (G M c : K) (h2 : (2 : K) ≠ 0) (hG : G ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0) :
    let rs := 2 * G * M / c ^ 2
    2 * G * M / rs = c ^ 2 ∧ rs ≠ 0 := by
  dsimp only
  have hrs : 2 * G * M / c ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero h2 hG) hM) (pow_ne_zero 2 hc)
  refine ⟨?_, hrs⟩
  field_simp [h2, hG, hM, hc]

/-- Laplace-Runge-Lenz vector A = p x L - mu*m*rhat is orthogonal to angular momentum L. -/
theorem runge_lenz_orthogonal_to_L {K : Type*} [CommRing K]
    (px py pz Lx Ly Lz rx ry rz k : K)
    (hrL : rx * Lx + ry * Ly + rz * Lz = 0) :
    let Ax := (py * Lz - pz * Ly) - k * rx
    let Ay := (pz * Lx - px * Lz) - k * ry
    let Az := (px * Ly - py * Lx) - k * rz
    Ax * Lx + Ay * Ly + Az * Lz = 0 := by
  dsimp only
  linear_combination -k * hrL

/-- Single-server Erlang-B blocking probability B(1, a) = a/(1+a) lies in [0, 1) and increases. -/
theorem erlang_b_one_server {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) (ha : 0 ≤ a) (hab : a < b) :
    let B (x : K) := x / (1 + x)
    0 ≤ B a ∧ B a < 1 ∧ B a < B b := by
  dsimp only
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  refine ⟨div_nonneg ha h1a.le, (div_lt_one h1a).mpr (by linarith), ?_⟩
  rw [div_lt_div_iff₀ h1a h1b]
  linarith

/-- Airy disk diffraction resolution improves (angle halves) whenever aperture diameter doubles. -/
theorem airy_disk_aperture_scaling {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k lam D : K) (hk : 0 < k) (hlam : 0 < lam) (hD : 0 < D) :
    k * lam / (2 * D) = (k * lam / D) / 2 ∧ k * lam / (2 * D) < k * lam / D := by
  refine ⟨by field_simp [hD.ne'], ?_⟩
  have h2D : D < 2 * D := by linarith
  exact div_lt_div_of_pos_left (mul_pos hk hlam) hD h2D

end J0AiryDiskTitiusBodeSchwarzschild
