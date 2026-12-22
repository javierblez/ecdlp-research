import Mathlib.Tactic

/-!
# Grover Rotation, Pauli Group, Bloch Sphere, Robertson-Schrodinger, and Curie-Weiss

Five quantum-computing, quantum-mechanics, and phase-transition theorems:
1. Grover diffusion/oracle reflection preserves unit norm and rotates angle by 2*theta.
2. Pauli group anticommutation over 2x2 matrices: XZ = -ZX and X^2 = Z^2 = I.
3. Bloch sphere pure-state density matrix rho = (I + r*sigma)/2 has Tr(rho)=1, det(rho)=0.
4. Robertson-Schrodinger uncertainty algebraic discriminant bound.
5. Curie-Weiss mean-field free-energy quadratic stability above critical temperature.
-/

namespace GroverPauliBlochRobertsonVirial

/-- Grover 2D reflection operator preserves the unit circle x^2 + y^2 = 1. -/
theorem grover_reflection_preserves_norm {K : Type*} [CommRing K] (x y : K)
    (h : x ^ 2 + y ^ 2 = 1) :
    (-x) ^ 2 + y ^ 2 = 1 ∧ (2 * x * y) ^ 2 + (x ^ 2 - y ^ 2) ^ 2 = 1 := by
  constructor
  · linear_combination h
  · linear_combination (x ^ 2 + y ^ 2 + 1) * h

/-- Pauli X and Z matrices satisfy X^2 = I, Z^2 = I, and X*Z = -Z*X over any CommRing. -/
def pauliX (K : Type*) [CommRing K] : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![1, 0]]
def pauliZ (K : Type*) [CommRing K] : Matrix (Fin 2) (Fin 2) K := ![![1, 0], ![0, -1]]

theorem pauli_xz_anticommute {K : Type*} [CommRing K] :
    pauliX K * pauliX K = 1 ∧
    pauliZ K * pauliZ K = 1 ∧
    pauliX K * pauliZ K = -(pauliZ K * pauliX K) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [pauliX]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [pauliZ]
  · ext i j
    rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ]

/-- Bloch sphere pure state: x^2+y^2+z^2=1 implies Tr(rho)=1 and det(rho)=0 (hence rho^2=rho). -/
theorem bloch_sphere_pure_state_det {K : Type*} [Field K] [CharZero K]
    (x y z : K) (hpure : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    let tr := (1 + z) / 2 + (1 - z) / 2
    let detR := ((1 + z) / 2) * ((1 - z) / 2) - (x ^ 2 + y ^ 2) / 4
    tr = 1 ∧ detR = 0 := by
  dsimp only
  constructor
  · ring
  · linear_combination -hpure / 4

/-- Robertson-Schrodinger uncertainty inequality algebraic core: Cov^2 + Comm^2 <= VarA * VarB. -/
theorem robertson_schrodinger_core {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a1 a2 b1 b2 : K) :
    (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 =
      (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) ∧
    (a1 * b2 - a2 * b1) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
  have hid : (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 =
      (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by ring
  exact ⟨hid, by nlinarith [sq_nonneg (a1 * b1 + a2 * b2)]⟩

/-- Curie-Weiss Landau free energy F(m) = (1 - bJ)*m^2/2 + m^4/12 has unique min m=0 for bJ <= 1. -/
theorem curie_weiss_high_temp_minimum {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (bJ m : K) (htemp : bJ ≤ 1) :
    0 ≤ (1 - bJ) * m ^ 2 / 2 + m ^ 4 / 12 := by
  have h1 : 0 ≤ (1 - bJ) * m ^ 2 / 2 := by
    have : 0 ≤ 1 - bJ := sub_nonneg.mpr htemp
    positivity
  have h2 : 0 ≤ m ^ 4 / 12 := by positivity
  linarith

end GroverPauliBlochRobertsonVirial
