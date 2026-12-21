import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B14A_2

def phi448 : ℤ := 2 ^ 224
def p448 : ℤ := phi448 * phi448 - phi448 - 1
def Bx448 : ℤ := 0x4f1970c66bed0ded221d15a622bf36da9e146570470f1767ea6de324a3d3a46412ae1af72ab66511433b80e18b00938e2626a82bc70cc05e
def By448 : ℤ := 0x693f46716eb6bc248876203756c9c7624bea73736ca3984087789c1e05a0c2d73ad3ff1ce67c39c4fdbd132c4ed7c8ad9808795bf230fa14

/-- Universal Goldilocks golden-ratio Karatsuba modular multiplication identity over ANY `CommRing R`:
    modulo `φ^2 - φ - 1`, multiplying two 2-limb numbers `(a0 + a1*φ)*(b0 + b1*φ)` folds cleanly to
    `(a0*b0 + a1*b1) + ((a0 + a1)*(b0 + b1) - a0*b0)*φ` using only 3 half-width multiplications! -/
theorem goldilocks_karatsuba_fold {R : Type*} [CommRing R] (phi a0 a1 b0 b1 : R) :
    (a0 + a1 * phi) * (b0 + b1 * phi) -
      ((a0 * b0 + a1 * b1) + ((a0 + a1) * (b0 + b1) - a0 * b0) * phi) =
      a1 * b1 * (phi ^ 2 - phi - 1) := by
  ring

/-- Machine-checked RFC 8032 `Ed448-Goldilocks` base-point certificate on
    `x^2 + y^2 ≡ 1 - 39081*x^2*y^2 (mod 2^448 - 2^224 - 1)`. -/
theorem ed448_concrete_cert :
    (0 < Bx448 ∧ Bx448 < p448 ∧ 0 < By448 ∧ By448 < p448) ∧
    (Bx448 ^ 2 + By448 ^ 2 - (1 - 39081 * Bx448 ^ 2 * By448 ^ 2)) % p448 = 0 := by
  unfold p448 phi448 Bx448 By448
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

end B14A_2
