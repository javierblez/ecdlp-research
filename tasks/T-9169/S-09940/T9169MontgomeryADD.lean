import Mathlib.Tactic

/-!
# T-9169 (`ECDLP.R394.H2`): Montgomery xADD biquadratic Vieta relations

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R394

/-- Projective `xADD` X-coordinate formula (using difference point Z-coordinate `Zm`). -/
def xaddX {R : Type*} [CommRing R] (X1 Z1 X2 Z2 Zm : R) : R :=
  Zm * ((X1 - Z1) * (X2 + Z2) + (X1 + Z1) * (X2 - Z2)) ^ 2

/-- Projective `xADD` Z-coordinate formula (using difference point X-coordinate `Xm`). -/
def xaddZ {R : Type*} [CommRing R] (X1 Z1 X2 Z2 Xm : R) : R :=
  Xm * ((X1 - Z1) * (X2 + Z2) - (X1 + Z1) * (X2 - Z2)) ^ 2

/-- `N_+ = B(y1 - y2)^2 - (A+x1+x2)(x1-x2)^2`. -/
def Nplus {R : Type*} [CommRing R] (A B x1 y1 x2 y2 : R) : R :=
  B * (y1 - y2) ^ 2 - (A + x1 + x2) * (x1 - x2) ^ 2

/-- `N_- = B(y1 + y2)^2 - (A+x1+x2)(x1-x2)^2`. -/
def Nminus {R : Type*} [CommRing R] (A B x1 y1 x2 y2 : R) : R :=
  B * (y1 + y2) ^ 2 - (A + x1 + x2) * (x1 - x2) ^ 2

/-- Curve right-hand side `x^3 + A x^2 + x`. -/
def fval {R : Type*} [CommRing R] (A x : R) : R := x ^ 3 + A * x ^ 2 + x

/-- `C = (A+x1+x2)(x1-x2)^2`. -/
def Cval {R : Type*} [CommRing R] (A x1 x2 : R) : R :=
  (A + x1 + x2) * (x1 - x2) ^ 2

/-- `F = f(x1)+f(x2)-C`. -/
def Fval {R : Type*} [CommRing R] (A x1 x2 : R) : R :=
  fval A x1 + fval A x2 - Cval A x1 x2

/-- **`ECDLP.R394.H2`**:
1. `X_+ = Z_- (2(X1 X2 - Z1 Z2))^2 = 4 Z_- (X1 X2 - Z1 Z2)^2`;
2. `Z_+ = X_- (2(X1 Z2 - Z1 X2))^2 = 4 X_- (X1 Z2 - Z1 X2)^2`;
3. biquadratic Vieta sum and product identities for `N_+, N_-` on
   two curve points. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ X1 Z1 X2 Z2 Zm : R,
      xaddX X1 Z1 X2 Z2 Zm = 4 * Zm * (X1 * X2 - Z1 * Z2) ^ 2) ∧
    (∀ X1 Z1 X2 Z2 Xm : R,
      xaddZ X1 Z1 X2 Z2 Xm = 4 * Xm * (X1 * Z2 - Z1 * X2) ^ 2) ∧
    (∀ A B x1 y1 x2 y2 : R,
      B * y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + x1 →
      B * y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + x2 →
      Nplus A B x1 y1 x2 y2 + Nminus A B x1 y1 x2 y2 =
          2 * (x1 * x2 + 1) * (x1 + x2) + 4 * A * x1 * x2 ∧
      Nplus A B x1 y1 x2 y2 * Nminus A B x1 y1 x2 y2 =
          (x1 - x2) ^ 2 * (x1 * x2 - 1) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X1 Z1 X2 Z2 Zm
    unfold xaddX
    ring
  · intro X1 Z1 X2 Z2 Xm
    unfold xaddZ
    ring
  · intro A B x1 y1 x2 y2 h1 h2
    constructor
    · unfold Nplus Nminus
      linear_combination 2 * h1 + 2 * h2
    · have hh1 : B * y1 ^ 2 - fval A x1 = 0 := by
        unfold fval; linear_combination h1
      have hh2 : B * y2 ^ 2 - fval A x2 = 0 := by
        unfold fval; linear_combination h2
      have hid :
          Nplus A B x1 y1 x2 y2 * Nminus A B x1 y1 x2 y2 -
            (x1 - x2) ^ 2 * (x1 * x2 - 1) ^ 2 =
          (2 * Fval A x1 x2 - 4 * fval A x2 +
              (B * y1 ^ 2 - fval A x1) - (B * y2 ^ 2 - fval A x2)) *
              (B * y1 ^ 2 - fval A x1) +
          (2 * Fval A x1 x2 - 4 * fval A x1 -
              (B * y1 ^ 2 - fval A x1) + (B * y2 ^ 2 - fval A x2)) *
              (B * y2 ^ 2 - fval A x2) := by
        unfold Nplus Nminus Fval Cval fval
        ring
      have hzero : Nplus A B x1 y1 x2 y2 * Nminus A B x1 y1 x2 y2 -
          (x1 - x2) ^ 2 * (x1 * x2 - 1) ^ 2 = 0 := by
        rw [hid, hh1, hh2]
        ring
      exact sub_eq_zero.mp hzero

end ECDLP.R394
