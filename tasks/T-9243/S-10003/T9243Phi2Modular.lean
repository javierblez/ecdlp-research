import Mathlib.Tactic

namespace ECDLP.R400

/-!
# Classical Modular Polynomial `Φ₂(X, Y)` (`ECDLP.R400.H1`)

We formalize the classical level-2 modular polynomial
```
Φ₂(X, Y) = X³ + Y³ - X²Y² + 1488(X²Y + XY²) - 162000(X² + Y²)
           + 40773375 XY + 8748000000(X + Y) - 157464000000000
```
over an arbitrary commutative ring `[CommRing R]` and machine-check:
1. Exact symmetry `Φ₂(X, Y) = Φ₂(Y, X)`.
2. The `j = 0` (`D = -3`) 2-isogeny factorization `Φ₂(0, Y) = (Y - 54000)³`
   (three 2-isogenies descending to `D = -12`, `j = 54000`).
3. The `j = 1728` (`D = -4`) 2-isogeny factorization
   `Φ₂(1728, Y) = (Y - 1728)(Y - 287496)²` (one self-isogeny and two
   2-isogenies descending to `D = -16`, `j = 287496`).
4. The CM diagonal factorization
   `Φ₂(X, X) = -(X - 1728)(X - 8000)(X + 3375)²` encoding all elliptic
   curves with a degree-2 endomorphism (`D = -4, -8, -7`).
-/

/-- The classical level-2 modular polynomial `Φ₂(X, Y)` over an arbitrary commutative ring. -/
def phi2 {R : Type*} [CommRing R] (X Y : R) : R :=
  X ^ 3 + Y ^ 3 - X ^ 2 * Y ^ 2
    + 1488 * (X ^ 2 * Y + X * Y ^ 2)
    - 162000 * (X ^ 2 + Y ^ 2)
    + 40773375 * X * Y
    + 8748000000 * (X + Y)
    - 157464000000000

/-- Symmetry of the classical level-2 modular polynomial: `Φ₂(X, Y) = Φ₂(Y, X)`. -/
theorem phi2_symm {R : Type*} [CommRing R] (X Y : R) :
    phi2 X Y = phi2 Y X := by
  unfold phi2
  ring

/-- `j = 0` 2-isogeny factorization: `Φ₂(0, Y) = (Y - 54000)³`. -/
theorem phi2_zero_left {R : Type*} [CommRing R] (Y : R) :
    phi2 0 Y = (Y - 54000) ^ 3 := by
  unfold phi2
  ring

/-- Symmetric `j = 0` 2-isogeny factorization: `Φ₂(X, 0) = (X - 54000)³`. -/
theorem phi2_zero_right {R : Type*} [CommRing R] (X : R) :
    phi2 X 0 = (X - 54000) ^ 3 := by
  rw [phi2_symm, phi2_zero_left]

/-- `j = 1728` 2-isogeny factorization: `Φ₂(1728, Y) = (Y - 1728)(Y - 287496)²`. -/
theorem phi2_1728_left {R : Type*} [CommRing R] (Y : R) :
    phi2 1728 Y = (Y - 1728) * (Y - 287496) ^ 2 := by
  unfold phi2
  ring

/-- Symmetric `j = 1728` 2-isogeny factorization: `Φ₂(X, 1728) = (X - 1728)(X - 287496)²`. -/
theorem phi2_1728_right {R : Type*} [CommRing R] (X : R) :
    phi2 X 1728 = (X - 1728) * (X - 287496) ^ 2 := by
  rw [phi2_symm, phi2_1728_left]

/-- CM diagonal factorization: `Φ₂(X, X) = -(X - 1728)(X - 8000)(X + 3375)²`. -/
theorem phi2_diag {R : Type*} [CommRing R] (X : R) :
    phi2 X X = -(X - 1728) * (X - 8000) * (X + 3375) ^ 2 := by
  unfold phi2
  ring

/-- Exact CM special-value vanishing evaluations of `Φ₂`. -/
theorem phi2_cm_vanishing {R : Type*} [CommRing R] :
    phi2 (0 : R) 54000 = 0
      ∧ phi2 (1728 : R) 1728 = 0
      ∧ phi2 (1728 : R) 287496 = 0
      ∧ phi2 (8000 : R) 8000 = 0
      ∧ phi2 (-3375 : R) (-3375) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [phi2_zero_left]; ring
  · rw [phi2_1728_left]; ring
  · rw [phi2_1728_left]; ring
  · rw [phi2_diag]; ring
  · rw [phi2_diag]; ring

/-- Bundled milestone theorem `ECDLP.R400.H1`: symmetry, `j = 0` and `j = 1728`
    2-isogeny factorizations, and CM diagonal factorization over any `[CommRing R]`. -/
theorem ecdlp_r400_h1 {R : Type*} [CommRing R] (X Y : R) :
    phi2 X Y = phi2 Y X
      ∧ phi2 0 Y = (Y - 54000) ^ 3
      ∧ phi2 1728 Y = (Y - 1728) * (Y - 287496) ^ 2
      ∧ phi2 X X = -(X - 1728) * (X - 8000) * (X + 3375) ^ 2 := by
  exact ⟨phi2_symm X Y, phi2_zero_left Y, phi2_1728_left Y, phi2_diag X⟩

end ECDLP.R400
