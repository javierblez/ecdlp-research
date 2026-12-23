import Mathlib.Tactic

namespace ECDLP.R333Classify

/-- `3`-division polynomial on `j = 0` curves: `ψ_3(x) = 3x(x^3+4b)`. -/
def j0Psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x ^ 4 + 12 * b * x

theorem j0_psi3_factor {R : Type*} [CommRing R] (b x : R) :
    j0Psi3 b x = 3 * x * (x ^ 3 + 4 * b) := by
  unfold j0Psi3
  ring

/-- CM equivariance of `ψ_3` modulo `p`. -/
theorem j0_psi3_cm_equivariance_mod (p : ℕ) [Fact (Nat.Prime p)]
    (b x ω : ZMod p) (hω : ω ^ 2 + ω + 1 = 0) :
    j0Psi3 b (ω * x) = ω * j0Psi3 b x := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rw [j0_psi3_factor, j0_psi3_factor]
  have hcube : (ω * x) ^ 3 = ω ^ 3 * x ^ 3 := by ring
  rw [hcube, hω3]
  ring

/-- Size enumeration for `E_b[3]`: with `s0 ∈ {0,1}` for the rational
`x=0` branch and `s3 ∈ {0,1}` for the cubic branch (and `s3 ≤ s0` because
`-3` is a square when `p = 1 (mod 3)`), the subgroup size
`1 + 2*s0 + 6*s3` is always one of `1, 3, 9`. -/
theorem j0_three_torsion_size_enumeration (s0 s3 : ℕ)
    (hs0 : s0 ≤ 1) (hs3 : s3 ≤ 1) (himp : s3 ≤ s0) :
    1 + 2 * s0 + 6 * s3 = 1 ∨
    1 + 2 * s0 + 6 * s3 = 3 ∨
    1 + 2 * s0 + 6 * s3 = 9 := by
  interval_cases s0 <;> interval_cases s3 <;> omega

/-- Concrete no-3-torsion branch condition: if `p = 1 (mod 3)`, `-3` is a
square, and `b` is a non-square, then `-3b` is also a non-square, so the
cubic branch contributes no `F_p`-points. -/
theorem j0_cubic_branch_nonresidue {F : Type*} [Field F]
    (b : F) (h3 : IsSquare (-3 : F)) (h3nz : (-3 : F) ≠ 0)
    (hb : ¬ IsSquare b) :
    ¬ IsSquare ((-3 : F) * b) := by
  intro h
  rcases h with ⟨y, hy⟩
  rcases h3 with ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    intro h0
    have hzz : z * z = 0 := by rw [h0]; ring
    rw [hzz] at hz
    exact h3nz hz
  apply hb
  refine ⟨y / z, ?_⟩
  have hval : y / z * (y / z) = (y * y) / (z * z) := by
    field_simp [hz0]
  rw [hval, ← hy, ← hz]
  have h3neq : (3 : F) ≠ 0 := by
    intro h
    apply h3nz
    linear_combination -h
  field_simp [h3neq]

/-- Packaged classification support. -/
theorem main (p : ℕ) [Fact (Nat.Prime p)] (b x ω : ZMod p)
    (hω : ω ^ 2 + ω + 1 = 0) (s0 s3 : ℕ)
    (hs0 : s0 ≤ 1) (hs3 : s3 ≤ 1) (himp : s3 ≤ s0) :
    (j0Psi3 b x = 3 * x * (x ^ 3 + 4 * b)) ∧
    (j0Psi3 b (ω * x) = ω * j0Psi3 b x) ∧
    (1 + 2 * s0 + 6 * s3 = 1 ∨
      1 + 2 * s0 + 6 * s3 = 3 ∨
      1 + 2 * s0 + 6 * s3 = 9) := by
  exact ⟨j0_psi3_factor b x,
    j0_psi3_cm_equivariance_mod p b x ω hω,
    j0_three_torsion_size_enumeration s0 s3 hs0 hs3 himp⟩

end ECDLP.R333Classify
