import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B27G_1

def eNorm {R : Type*} [CommRing R] (x : R × R) : R :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def eMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Fundamental `j = 0` Eisenstein Principal-Ideal GLV Kernel Lattice Theorem over ANY `CommRing R`:
    for `α = (a, b)` with norm `r = a^2 - a*b + b^2`, `v1 = (a, b)` and `v2 = (-b, a - b)` form an
    equilateral hexagonal basis of determinant `r` (`eNorm v1 = eNorm v2 = eNorm (v1 + v2) = r`),
    and `a + b*λ = q*r` automatically implies `b*(-b + λ*(a - b)) = r*((a - b)*q - 1)`! -/
theorem eisenstein_ideal_glv_kernel_lattice {R : Type*} [CommRing R]
    (a b c d lam q : R)
    (hker1 : a + b * lam = q * (a ^ 2 - a * b + b ^ 2)) :
    let r := a ^ 2 - a * b + b ^ 2
    let v1 := (a, b)
    let v2 := (-b, a - b)
    (v1.1 * v2.2 - v2.1 * v1.2 = r) ∧
    (eNorm v1 = r ∧ eNorm v2 = r ∧ eNorm (v1.1 + v2.1, v1.2 + v2.2) = r) ∧
    (eNorm (eMul (a, b) (c, d)) = eNorm (a, b) * eNorm (c, d)) ∧
    (b * (-b + lam * (a - b)) = r * ((a - b) * q - 1)) := by
  dsimp only [eNorm, eMul]
  refine ⟨by ring, ⟨by ring, by ring, by ring⟩, by ring, ?_⟩
  have hbl : b * lam = q * (a ^ 2 - a * b + b ^ 2) - a := by
    calc b * lam = (a + b * lam) - a := by ring
      _ = q * (a ^ 2 - a * b + b ^ 2) - a := by rw [hker1]
  calc b * (-b + lam * (a - b)) = -b ^ 2 + (a - b) * (b * lam) := by ring
    _ = -b ^ 2 + (a - b) * (q * (a ^ 2 - a * b + b ^ 2) - a) := by rw [hbl]
    _ = (a ^ 2 - a * b + b ^ 2) * ((a - b) * q - 1) := by ring

end B27G_1
