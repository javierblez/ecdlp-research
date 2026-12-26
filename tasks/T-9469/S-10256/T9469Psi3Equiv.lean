import Mathlib.Tactic

/-!
# T-9469 (`ECDLP.R972J0.H3`): Weight-1 `β`-Equivariance of `ψ_3(x) = 3x(x^3 + 4b)`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R972J0` (Wave R972 on `T-0104`):
1. Exact reduction contract `ECDLP.R972J0.H3` over any `[CommRing R]` (purely constructive):
   `ψ_3(b, ω * x) = ω * ψ_3(b, x)` whenever `ω^2 + ω + 1 = 0`.
2. Inductive `ω^k` weight-1 equivariance, 3-torsion root `G_6`-closure (and iff over any `[Field F]`),
   exact root classification `ψ_3(b, x) = 0 ↔ x = 0 ∨ x^3 = -4 * b` (`3 ≠ 0`),
   weight-8 sextic-scaling covariance `ψ_3(u^6 * b, u^2 * x) = u^8 * ψ_3(b, x)`,
   weight-0 `f_4` invariance, weight-1 doubling numerator `φ_2` equivariance, and zero-sum orbits.
-/

namespace ECDLP.R972J0

/-- 3-division polynomial `ψ_3(b, x) = 3 * x * (x^3 + 4 * b)` for `E_b : y^2 = x^3 + b`. -/
def psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

/-- Reduced 4-division polynomial factor `f_4(b, x) = 2 * (x^6 + 20 * b * x^3 - 8 * b^2)`
for `E_b : y^2 = x^3 + b`. -/
def f4 {R : Type*} [CommRing R] (b x : R) : R :=
  2 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)

/-- Doubling x-numerator `dblNum(b, x) = x * (x^3 - 8 * b)` for `E_b : y^2 = x^3 + b`. -/
def dblNum {R : Type*} [CommRing R] (b x : R) : R :=
  x * (x ^ 3 - 8 * b)

/-- Exact reduction contract `ECDLP.R972J0.H3`: over any `[CommRing R]`, given
`ω^2 + ω + 1 = 0`, `psi3 b (ω * x) = ω * psi3 b x`. -/
theorem H3 {R : Type*} [CommRing R] (b ω x : R) (hω : ω ^ 2 + ω + 1 = 0) :
    psi3 b (ω * x) = ω * psi3 b x := by
  unfold psi3
  linear_combination 3 * ω * x ^ 4 * (ω - 1) * hω

/-- Unfolded explicit form of `ECDLP.R972J0.H3`. -/
theorem H3_explicit {R : Type*} [CommRing R] (b ω x : R) (hω : ω ^ 2 + ω + 1 = 0) :
    3 * (ω * x) * ((ω * x) ^ 3 + 4 * b) = ω * (3 * x * (x ^ 3 + 4 * b)) :=
  H3 b ω x hω

/-- Inductive weight-1 equivariance for all powers `ω^k` (`k : ℕ`). -/
theorem psi3_omega_pow {R : Type*} [CommRing R] (b ω x : R) (hω : ω ^ 2 + ω + 1 = 0) (k : ℕ) :
    psi3 b (ω ^ k * x) = ω ^ k * psi3 b x := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hmul : ω ^ (n + 1) * x = ω * (ω ^ n * x) := by ring
    rw [hmul, H3 b ω (ω ^ n * x) hω, ih]
    ring

/-- 3-torsion root closure under `φ` over any `[CommRing R]`:
`psi3 b x = 0 → psi3 b (ω * x) = 0 ∧ psi3 b (ω^2 * x) = 0`. -/
theorem psi3_root_phi_closed {R : Type*} [CommRing R] {b ω x : R}
    (hω : ω ^ 2 + ω + 1 = 0) (h0 : psi3 b x = 0) :
    psi3 b (ω * x) = 0 ∧ psi3 b (ω ^ 2 * x) = 0 := by
  constructor
  · rw [H3 b ω x hω, h0, mul_zero]
  · rw [psi3_omega_pow b ω x hω 2, h0, mul_zero]

/-- Exact iff root invariance over any `[Field F]`: `psi3 b (ω * x) = 0 ↔ psi3 b x = 0`. -/
theorem psi3_root_phi_iff {F : Type*} [Field F] {b ω x : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    psi3 b (ω * x) = 0 ↔ psi3 b x = 0 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hωne : ω ≠ 0 := by
    intro h0
    rw [h0] at hω3
    norm_num at hω3
  rw [H3 b ω x hω, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hωne, Or.inr⟩

/-- Exact 3-torsion abscissa classification over any `[Field F]` with `(3 : F) ≠ 0`:
`psi3 b x = 0 ↔ x = 0 ∨ x^3 = -4 * b`. -/
theorem psi3_eq_zero_iff {F : Type*} [Field F] {b x : F} (h3 : (3 : F) ≠ 0) :
    psi3 b x = 0 ↔ x = 0 ∨ x ^ 3 = -4 * b := by
  unfold psi3
  rw [mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h30 | hx) | hcub)
    · exact absurd h30 h3
    · exact Or.inl hx
    · exact Or.inr (by linear_combination hcub)
  · rintro (rfl | hcub)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (by linear_combination hcub)

/-- Weight-8 covariance of `ψ_3` under sextic scaling `(b, x) ↦ (u^6 * b, u^2 * x)`. -/
theorem psi3_sextic_scaling {R : Type*} [CommRing R] (b u x : R) :
    psi3 (u ^ 6 * b) (u ^ 2 * x) = u ^ 8 * psi3 b x := by
  unfold psi3
  ring

/-- Weight-0 invariance of `f_4(b, x)` and weight-1 equivariance of `dblNum(b, x)` under `x ↦ ω * x`. -/
theorem f4_and_dblNum_equiv {R : Type*} [CommRing R] (b ω x : R) (hω : ω ^ 2 + ω + 1 = 0) :
    f4 b (ω * x) = f4 b x ∧ dblNum b (ω * x) = ω * dblNum b x := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  unfold f4 dblNum
  constructor
  · calc
      2 * ((ω * x) ^ 6 + 20 * b * (ω * x) ^ 3 - 8 * b ^ 2)
          = 2 * ((ω ^ 3) ^ 2 * x ^ 6 + 20 * b * (ω ^ 3) * x ^ 3 - 8 * b ^ 2) := by ring
      _ = 2 * (1 ^ 2 * x ^ 6 + 20 * b * 1 * x ^ 3 - 8 * b ^ 2) := by rw [hω3]
      _ = 2 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) := by ring
  · linear_combination ω * x ^ 4 * (ω - 1) * hω

/-- Zero-sum orbit identity: `psi3 b x + psi3 b (ω * x) + psi3 b (ω^2 * x) = 0`. -/
theorem psi3_orbit_sum_zero {R : Type*} [CommRing R] (b ω x : R) (hω : ω ^ 2 + ω + 1 = 0) :
    psi3 b x + psi3 b (ω * x) + psi3 b (ω ^ 2 * x) = 0 := by
  rw [H3 b ω x hω, psi3_omega_pow b ω x hω 2]
  linear_combination psi3 b x * hω

end ECDLP.R972J0
