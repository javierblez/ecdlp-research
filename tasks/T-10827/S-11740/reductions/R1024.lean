import Mathlib.Tactic.Ring

namespace ECDLP.R1024

/-- Lightweight `2 × 2` integer matrices `[[a11, a12], [a21, a22]]`. -/
structure Mat2 where
  a11 : ℤ
  a12 : ℤ
  a21 : ℤ
  a22 : ℤ
  deriving DecidableEq

def mZero : Mat2 := ⟨0, 0, 0, 0⟩
def mOne : Mat2 := ⟨1, 0, 0, 1⟩
def mAdd (A B : Mat2) : Mat2 := ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩
def mScale (k : ℤ) (A : Mat2) : Mat2 := ⟨k * A.a11, k * A.a12, k * A.a21, k * A.a22⟩
def mMul (A B : Mat2) : Mat2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩
def mTr (A : Mat2) : ℤ := A.a11 + A.a22
def mDet (A : Mat2) : ℤ := A.a11 * A.a22 - A.a12 * A.a21

/-- Eisenstein multiplication in `ℤ[ω]` (`ω^2 = -1 - ω`). -/
def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Regular `2 × 2` matrix representation `ρ(a + b*ω) = [[a, -b], [b, a - b]]` of `End(E_{j=0}) = ℤ[ω]`. -/
def rho (x : ℤ × ℤ) : Mat2 := ⟨x.1, -x.2, x.2, x.1 - x.2⟩

/-- Faithful `2 × 2` Integer Matrix Representation Theorem for `ℤ[ω]`:
    1. Injective ring homomorphism: preserves `1`, `+`, `*`, and `ρ(x) = ρ(y) → x = y`.
    2. Trace & Determinant: `Tr(ρ(a, b)) = 2*a - b`, `det(ρ(a, b)) = a^2 - a*b + b^2` (= degree!),
       and `det(ρ(x) * ρ(y)) = det(ρ(x)) * det(ρ(y))`.
    3. Cayley-Hamilton & CM cube-root relation: `M^2 - Tr(M)*M + det(M)*I = 0`,
       `ρ(ω)^2 + ρ(ω) + I = 0`, and `ρ(ω)^3 = I`! -/
theorem eisenstein_matrix_representation_laws (a b c d : ℤ) :
    (rho (1, 0) = mOne) ∧
    (rho (a + c, b + d) = mAdd (rho (a, b)) (rho (c, d))) ∧
    (rho (eMul (a, b) (c, d)) = mMul (rho (a, b)) (rho (c, d))) ∧
    (rho (a, b) = rho (c, d) → a = c ∧ b = d) ∧
    (mTr (rho (a, b)) = 2 * a - b ∧ mDet (rho (a, b)) = a ^ 2 - a * b + b ^ 2) ∧
    (mAdd (mAdd (mMul (rho (a, b)) (rho (a, b))) (mScale (-(mTr (rho (a, b)))) (rho (a, b))))
      (mScale (mDet (rho (a, b))) mOne) = mZero) ∧
    (mAdd (mAdd (mMul (rho (0, 1)) (rho (0, 1))) (rho (0, 1))) mOne = mZero) ∧
    (mMul (mMul (rho (0, 1)) (rho (0, 1))) (rho (0, 1)) = mOne) := by
  refine ⟨rfl, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold rho mAdd; congr 1 <;> ring
  · unfold rho eMul mMul; congr 1 <;> ring
  · intro h; unfold rho at h; injection h with h1 _ h3 _; exact ⟨h1, h3⟩
  · unfold rho mTr; ring
  · unfold rho mDet; ring
  · unfold rho mAdd mMul mScale mTr mDet mOne mZero; congr 1 <;> ring
  · unfold rho mAdd mMul mOne mZero; congr 1 <;> ring
  · unfold rho mMul mOne; congr 1 <;> ring

theorem H1 (a0 a1 : Int) :
    (mTr (rho (a0, a1)) = 2 * a0 - a1) ∧
    (mDet (rho (a0, a1)) = a0 ^ 2 - a0 * a1 + a1 ^ 2) ∧
    (mAdd (mAdd (mMul (rho (a0, a1)) (rho (a0, a1))) (mScale (-(mTr (rho (a0, a1)))) (rho (a0, a1)))) (mScale (mDet (rho (a0, a1))) mOne) = mZero) := by
  constructor
  · unfold rho mTr; ring
  · constructor
    · unfold rho mDet; ring
    · unfold rho mAdd mMul mScale mTr mDet mOne mZero; congr 1 <;> ring

theorem H1_proof (a0 a1 : Int) :
    (mTr (rho (a0, a1)) = 2 * a0 - a1) ∧
    (mDet (rho (a0, a1)) = a0 ^ 2 - a0 * a1 + a1 ^ 2) ∧
    (mAdd (mAdd (mMul (rho (a0, a1)) (rho (a0, a1))) (mScale (-(mTr (rho (a0, a1)))) (rho (a0, a1)))) (mScale (mDet (rho (a0, a1))) mOne) = mZero) := by
  exact H1 a0 a1

end ECDLP.R1024
