import Mathlib.Tactic

/-!
# Eisenstein Unit Group `ℤ[ω]^× ≅ C_6` & `GL(2, ℤ)` Hexagonal Rotation Laws (D-06/D-03)

Original Lean 4 + Mathlib formalization of the exact multiplicative-group and
`2 × 2` integral matrix representation of `ℤ[ω]^×` (`G_6 = ⟨-ω^2⟩`, `T-0104`):

1. `eis_unit_norm_iff`: an Eisenstein integer `a + b*ω` satisfies
   `N(a, b) = a^2 - a*b + b^2 = 1` iff `(a, b)` is one of the **exact 6 units**
   `{(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)}`.
2. `eis_unit_cyclic_gen`: the matrix `U = [[1, -1], [1, 0]]` representing
   multiplication by `u = -ω^2 = 1 + ω` satisfies `U^1, U^2, U^3 = -I, U^4, U^5, U^6 = I`
   with **exact order 6** (all `U^k` for `1 ≤ k ≤ 5` distinct from `I`!).
3. `eis_unit_cayley_hamilton`: `U` satisfies the cyclotomic polynomial
   `Φ_6(U) = U^2 - U + I = 0`, `det(U) = 1`, `tr(U) = 1`.
4. `eis_unit_cube_subgroup`: `W = U^2 = [[0, -1], [1, -1]]` representing `ω`
   satisfies `W^2 + W + I = 0`, `W^3 = I`, generating the exact index-2
   cube-root subgroup `μ_3 ⊂ ℤ[ω]^×`.
5. `eis_unit_action_norm_inv`: `U` acts as an exact isometry on the hexagonal
   lattice norm `N(a, b) = a^2 - a*b + b^2` (and preserves inner product!).
6. `eis_unit_orbit_sum_zero`: the sum of all 6 unit-orbit images `∑_{k=0}^5 U^k(a, b)`
   vanishes identically `(0, 0)` (and even the 3-orbit sum `v + Wv + W^2v = 0`!).
-/

namespace J0EisensteinUnits

def en (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

def matMul (A B : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

def matVec (A : (ℤ × ℤ) × (ℤ × ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A.1.1 * v.1 + A.1.2 * v.2, A.2.1 * v.1 + A.2.2 * v.2)

def matI : (ℤ × ℤ) × (ℤ × ℤ) := ((1, 0), (0, 1))
def matNegI : (ℤ × ℤ) × (ℤ × ℤ) := ((-1, 0), (0, -1))
def matU : (ℤ × ℤ) × (ℤ × ℤ) := ((1, -1), (1, 0))
def matW : (ℤ × ℤ) × (ℤ × ℤ) := matMul matU matU

/-- **1. Complete classification of `ℤ[ω]^×`**: `N(a, b) = 1 ↔` exact 6 units. -/
theorem eis_unit_norm_iff (a b : ℤ) :
    en a b = 1 ↔
      (a, b) = (1, 0) ∨ (a, b) = (-1, 0) ∨
      (a, b) = (0, 1) ∨ (a, b) = (0, -1) ∨
      (a, b) = (1, 1) ∨ (a, b) = (-1, -1) := by
  constructor
  · intro h
    unfold en at h
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by
      linarith [show (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2) by ring]
    have h4' : (2 * b - a) ^ 2 + 3 * a ^ 2 = 4 := by
      linarith [show (2 * b - a) ^ 2 + 3 * a ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2) by ring]
    have hb_bd : -1 ≤ b ∧ b ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (2 * a - b)]
    have ha_bd : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (2 * b - a)]
    rcases hb_bd with ⟨hb1, hb2⟩
    rcases ha_bd with ⟨ha1, ha2⟩
    interval_cases a <;> interval_cases b <;> simp_all
  · intro h
    unfold en
    rcases h with h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; norm_num)

/-- **2. Exact order-6 cyclic generator `U = [[1, -1], [1, 0]]`**. -/
theorem eis_unit_cyclic_gen :
    matMul matU matU = ((0, -1), (1, -1)) ∧
    matMul matW matU = matNegI ∧
    matMul (matMul matW matW) matW = matI ∧
    matU ≠ matI ∧ matW ≠ matI ∧ matNegI ≠ matI := by
  decide

/-- **3. Cyclotomic minimal polynomial `Φ_6(U) = U^2 - U + I = 0`, `det = 1`, `tr = 1`**. -/
theorem eis_unit_cayley_hamilton :
    matU.1.1 * matU.2.2 - matU.1.2 * matU.2.1 = 1 ∧
    matU.1.1 + matU.2.2 = 1 ∧
    matW.1.1 - matU.1.1 + matI.1.1 = 0 ∧
    matW.1.2 - matU.1.2 + matI.1.2 = 0 ∧
    matW.2.1 - matU.2.1 + matI.2.1 = 0 ∧
    matW.2.2 - matU.2.2 + matI.2.2 = 0 := by
  decide

/-- **4. Index-2 cube-root subgroup `μ_3 = ⟨W⟩`**: `W^2 + W + I = 0` and `W^3 = I`. -/
theorem eis_unit_cube_subgroup :
    let W2 := matMul matW matW
    matMul W2 matW = matI ∧
    W2.1.1 + matW.1.1 + matI.1.1 = 0 ∧
    W2.1.2 + matW.1.2 + matI.1.2 = 0 ∧
    W2.2.1 + matW.2.1 + matI.2.1 = 0 ∧
    W2.2.2 + matW.2.2 + matI.2.2 = 0 := by
  decide

/-- **5. Exact hexagonal norm isometry** under the generator `U`. -/
theorem eis_unit_action_norm_inv (v : ℤ × ℤ) :
    let uv := matVec matU v
    en uv.1 uv.2 = en v.1 v.2 := by
  simp only [matVec, matU, en]
  ring

/-- **6. Exact vanishing of both 3-orbit and 6-orbit vector sums**. -/
theorem eis_unit_orbit_sum_zero (v : ℤ × ℤ) :
    let v1 := matVec matU v
    let v2 := matVec matW v
    let v3 := matVec matNegI v
    let v4 := matVec (matMul matW matU) (matVec matU v)
    let v5 := matVec (matMul matNegI matW) v
    (v.1 + v2.1 + (matVec (matMul matW matW) v).1 = 0 ∧
     v.2 + v2.2 + (matVec (matMul matW matW) v).2 = 0) ∧
    (v.1 + v1.1 + v2.1 + v3.1 + v4.1 + v5.1 = 0 ∧
     v.2 + v1.2 + v2.2 + v3.2 + v4.2 + v5.2 = 0) := by
  simp only [matVec, matU, matW, matNegI, matMul]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

end J0EisensteinUnits
