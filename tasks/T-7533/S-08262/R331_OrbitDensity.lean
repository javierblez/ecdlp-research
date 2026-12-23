import Mathlib.Tactic

namespace ECDLP.R331Orbit

/-- Elementary symmetric polynomials in three x-coordinates. -/
def e1 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R := x1 + x2 + x3
def e2 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  x1 * x2 + x1 * x3 + x2 * x3
def e3 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R := x1 * x2 * x3

/-- Semaev `f_3` on `j = 0` curves. -/
def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (e2 x1 x2 x3) ^ 2 - 4 * (e1 x1 x2 x3) * (e3 x1 x2 x3)
    - 4 * b * (e1 x1 x2 x3)

/-- Cube-root scaling / CM equivariance: if `ω^3 = 1`, then scaling all
three x-coordinates by `ω` scales `f_3` by `ω`. -/
theorem semaev3_omega_equivariant {R : Type*} [CommRing R]
    (b x1 x2 x3 ω : R) (hω : ω ^ 3 = 1) :
    f3 b (ω * x1) (ω * x2) (ω * x3) = ω * f3 b x1 x2 x3 := by
  have hω4 : ω ^ 4 = ω := by
    calc
      ω ^ 4 = ω * ω ^ 3 := by ring
      _ = ω * 1 := by rw [hω]
      _ = ω := by ring
  have hscale : f3 b (ω * x1) (ω * x2) (ω * x3) =
      ω ^ 4 * ((e2 x1 x2 x3) ^ 2
        - 4 * (e1 x1 x2 x3) * (e3 x1 x2 x3))
        - 4 * b * ω * (e1 x1 x2 x3) := by
    simp only [f3, e1, e2, e3]
    ring
  rw [hscale, hω4]
  simp only [f3]
  ring

/-- If a closure factor base has size at most `3B`, the naive unordered
triple-relation count scales by at most the constant factor `27`:
`S^3 ≤ 27 B^3`. -/
theorem orbit_closure_triple_gain_bound (B S : ℕ) (hS : S ≤ 3 * B) :
    S ^ 3 ≤ 27 * B ^ 3 := by
  calc
    S ^ 3 ≤ (3 * B) ^ 3 := by
      exact pow_le_pow_left₀ (Nat.zero_le S) hS 3
    _ = 27 * B ^ 3 := by ring

/-- Kernel-checked bit-length bounds for the six deterministic 14/16/18-bit
test primes used in the benchmark. -/
theorem orbit_density_curve_bits :
    (2 ^ 13 < 8287 ∧ 8287 < 2 ^ 14) ∧
    (2 ^ 13 < 8311 ∧ 8311 < 2 ^ 14) ∧
    (2 ^ 15 < 32803 ∧ 32803 < 2 ^ 16) ∧
    (2 ^ 15 < 32839 ∧ 32839 < 2 ^ 16) ∧
    (2 ^ 17 < 131203 ∧ 131203 < 2 ^ 18) ∧
    (2 ^ 17 < 131251 ∧ 131251 < 2 ^ 18) := by
  norm_num

/-- Packaged CM-orbit density support facts. -/
theorem main {R : Type*} [CommRing R]
    (b x1 x2 x3 ω : R) (hω : ω ^ 3 = 1)
    (B S : ℕ) (hS : S ≤ 3 * B) :
    (f3 b (ω * x1) (ω * x2) (ω * x3) = ω * f3 b x1 x2 x3) ∧
    (S ^ 3 ≤ 27 * B ^ 3) ∧
    (2 ^ 17 < 131203 ∧ 131203 < 2 ^ 18) := by
  exact ⟨semaev3_omega_equivariant b x1 x2 x3 ω hω,
    orbit_closure_triple_gain_bound B S hS,
    orbit_density_curve_bits.2.2.2.2.1⟩

end ECDLP.R331Orbit
