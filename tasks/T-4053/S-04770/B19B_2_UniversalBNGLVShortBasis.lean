import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace B19B_2

def rBN {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

def lamBN {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Universal Barreto-Naehrig Optimal Hexagonal GLV Short Lattice Basis Theorem over ANY `CommRing R`:
    for EVERY BN curve `r_BN(u)` with GLV eigenvalue `λ_BN(u) = 36u^3 + 18u^2 + 6u + 1`,
    the closed-form basis `v1 = (6u^2 + 4u + 1, 2u + 1)`, `v2 = (-(2u + 1), 6u^2 + 2u)` satisfies:
    1. Exact kernel membership `v1.x + v1.y * λ = 2 * r_BN(u)` and `v2.x + v2.y * λ = (6u - 1) * r_BN(u)`.
    2. Exact lattice determinant `v1.x * v2.y - v1.y * v2.x = r_BN(u)` (generates the FULL kernel lattice!).
    3. Exact Eisenstein `ω`-rotation `v2 = (-v1.y, v1.x - v1.y)` and equal Eisenstein norms
       `v1.x^2 - v1.x*v1.y + v1.y^2 = v2.x^2 - v2.x*v2.y + v2.y^2 = r_BN(u)`! -/
theorem universal_bn_glv_optimal_basis {R : Type*} [CommRing R] (u : R) :
    let v1x := 6 * u ^ 2 + 4 * u + 1
    let v1y := 2 * u + 1
    let v2x := -(2 * u + 1)
    let v2y := 6 * u ^ 2 + 2 * u
    (v1x + v1y * lamBN u = 2 * rBN u) ∧
    (v2x + v2y * lamBN u = (6 * u - 1) * rBN u) ∧
    (v1x * v2y - v1y * v2x = rBN u) ∧
    (v2x = -v1y ∧ v2y = v1x - v1y) ∧
    (v1x ^ 2 - v1x * v1y + v1y ^ 2 = rBN u) ∧
    (v2x ^ 2 - v2x * v2y + v2y ^ 2 = rBN u) := by
  unfold rBN lamBN
  dsimp only
  exact ⟨by ring, by ring, by ring, ⟨by ring, by ring⟩, by ring, by ring⟩

def uBN254 : ℤ := 4965661367192848881

/-- Concrete Ethereum `BN254` instantiation certifying `< 2^128` short GLV basis vectors. -/
theorem bn254_glv_basis_concrete_bounds :
    let v1x := 6 * uBN254 ^ 2 + 4 * uBN254 + 1
    let v1y := 2 * uBN254 + 1
    let v2y := 6 * uBN254 ^ 2 + 2 * uBN254
    (0 < v1x ∧ v1x < 2 ^ 128) ∧
    (0 < v1y ∧ v1y < 2 ^ 64) ∧
    (0 < v2y ∧ v2y < 2 ^ 128) := by
  dsimp only
  unfold uBN254
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

end B19B_2
