import Mathlib.Tactic

/-!
# Co-Z conjugate addition (`ZADDC`) and `j = 0` CM `phi`-commutativity

Meloni's Co-Z representation stores two Jacobian points with a shared `Z`-coordinate:
`(X1 : Y1 : Z)` and `(X2 : Y2 : Z)` on `Y^2 = X^3 + b * Z^6`.

The Co-Z rescaling with `u = X2 - X1` gives

  `W1 = X1 * u^2`, `W2 = X2 * u^2`, `A1 = Y1 * u^3`, `Z3 = Z * u`.

Conjugate addition outputs both `P + Q` and `P - Q` sharing the same `Z3`:

  `X3+ = (Y2 - Y1)^2 - W1 - W2`
  `Y3+ = (Y2 - Y1) * (W1 - X3+) - A1`

  `X3- = (Y1 + Y2)^2 - W1 - W2`
  `Y3- = -(Y1 + Y2) * (W1 - X3-) - A1`.

Over any commutative ring with `beta^3 = 1`, this file proves the exact conjugate
gap `X3- - X3+ = 4 * Y1 * Y2`, exact `phi`-invariance of `W1, W2, A1` under
`(X1, X2) -> (beta * X1, beta * X2)`, and the projective Jacobian equivalence

  `(X3+ : Y3+ : beta * Z3) ~ (beta * X3+ : Y3+ : Z3)`,

which expresses that Co-Z addition commutes with the `j = 0` CM endomorphism
`phi(X : Y : Z) = (beta * X : Y : Z)`.
-/

namespace ECDLP.R388J0

variable {R : Type*} [CommRing R]

/-- Shared Co-Z difference `u = X2 - X1`. -/
def cozU (X1 X2 : R) : R := X2 - X1

/-- First rescaled `X`-coordinate `W1 = X1 * u^2`. -/
def cozW1 (X1 X2 : R) : R := X1 * (X2 - X1) ^ 2

/-- Second rescaled `X`-coordinate `W2 = X2 * u^2`. -/
def cozW2 (X1 X2 : R) : R := X2 * (X2 - X1) ^ 2

/-- First rescaled `Y`-coordinate `A1 = Y1 * u^3`. -/
def cozA1 (X1 X2 Y1 : R) : R := Y1 * (X2 - X1) ^ 3

/-- Shared `Z`-coordinate of the Co-Z sum and conjugate sum. -/
def zaddcZ3 (X1 X2 Z : R) : R := Z * (X2 - X1)

/-- `X`-coordinate of the `ZADDC` sum `P + Q`. -/
def zaddcXPlus (X1 X2 Y1 Y2 : R) : R :=
  (Y2 - Y1) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2

/-- `Y`-coordinate of the `ZADDC` sum `P + Q`. -/
def zaddcYPlus (X1 X2 Y1 Y2 : R) : R :=
  (Y2 - Y1) * (cozW1 X1 X2 - zaddcXPlus X1 X2 Y1 Y2) - cozA1 X1 X2 Y1

/-- `X`-coordinate of the `ZADDC` conjugate `P - Q`. -/
def zaddcXMinus (X1 X2 Y1 Y2 : R) : R :=
  (Y1 + Y2) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2

/-- `Y`-coordinate of the `ZADDC` conjugate `P - Q`. -/
def zaddcYMinus (X1 X2 Y1 Y2 : R) : R :=
  -(Y1 + Y2) * (cozW1 X1 X2 - zaddcXMinus X1 X2 Y1 Y2) - cozA1 X1 X2 Y1

/-- `j = 0` CM endomorphism `phi(X : Y : Z) = (beta * X : Y : Z)`. -/
def cmPhi (beta X Y Z : R) : R × R × R := (beta * X, Y, Z)

lemma cozW1_phi (X1 X2 beta : R) (hbeta : beta ^ 3 = 1) :
    cozW1 (beta * X1) (beta * X2) = cozW1 X1 X2 := by
  unfold cozW1
  calc
    (beta * X1) * (beta * X2 - beta * X1) ^ 2
        = beta ^ 3 * (X1 * (X2 - X1) ^ 2) := by ring
    _ = X1 * (X2 - X1) ^ 2 := by rw [hbeta, one_mul]

lemma cozW2_phi (X1 X2 beta : R) (hbeta : beta ^ 3 = 1) :
    cozW2 (beta * X1) (beta * X2) = cozW2 X1 X2 := by
  unfold cozW2
  calc
    (beta * X2) * (beta * X2 - beta * X1) ^ 2
        = beta ^ 3 * (X2 * (X2 - X1) ^ 2) := by ring
    _ = X2 * (X2 - X1) ^ 2 := by rw [hbeta, one_mul]

lemma cozA1_phi (X1 X2 Y1 beta : R) (hbeta : beta ^ 3 = 1) :
    cozA1 (beta * X1) (beta * X2) Y1 = cozA1 X1 X2 Y1 := by
  unfold cozA1
  calc
    Y1 * (beta * X2 - beta * X1) ^ 3
        = beta ^ 3 * (Y1 * (X2 - X1) ^ 3) := by ring
    _ = Y1 * (X2 - X1) ^ 3 := by rw [hbeta, one_mul]

lemma zaddcXPlus_phi (X1 X2 Y1 Y2 beta : R) (hbeta : beta ^ 3 = 1) :
    zaddcXPlus (beta * X1) (beta * X2) Y1 Y2 = zaddcXPlus X1 X2 Y1 Y2 := by
  unfold zaddcXPlus
  rw [cozW1_phi X1 X2 beta hbeta, cozW2_phi X1 X2 beta hbeta]

lemma zaddcXMinus_phi (X1 X2 Y1 Y2 beta : R) (hbeta : beta ^ 3 = 1) :
    zaddcXMinus (beta * X1) (beta * X2) Y1 Y2 = zaddcXMinus X1 X2 Y1 Y2 := by
  unfold zaddcXMinus
  rw [cozW1_phi X1 X2 beta hbeta, cozW2_phi X1 X2 beta hbeta]

lemma zaddcYPlus_phi (X1 X2 Y1 Y2 beta : R) (hbeta : beta ^ 3 = 1) :
    zaddcYPlus (beta * X1) (beta * X2) Y1 Y2 = zaddcYPlus X1 X2 Y1 Y2 := by
  unfold zaddcYPlus
  rw [cozW1_phi X1 X2 beta hbeta, zaddcXPlus_phi X1 X2 Y1 Y2 beta hbeta,
    cozA1_phi X1 X2 Y1 beta hbeta]

lemma zaddcYMinus_phi (X1 X2 Y1 Y2 beta : R) (hbeta : beta ^ 3 = 1) :
    zaddcYMinus (beta * X1) (beta * X2) Y1 Y2 = zaddcYMinus X1 X2 Y1 Y2 := by
  unfold zaddcYMinus
  rw [cozW1_phi X1 X2 beta hbeta, zaddcXMinus_phi X1 X2 Y1 Y2 beta hbeta,
    cozA1_phi X1 X2 Y1 beta hbeta]

lemma zaddcZ3_phi (X1 X2 Z beta : R) :
    zaddcZ3 (beta * X1) (beta * X2) Z = beta * zaddcZ3 X1 X2 Z := by
  unfold zaddcZ3
  ring

/-- The `j = 0` CM endomorphism preserves the curve `Y^2 = X^3 + b Z^6`
when `beta^3 = 1`. -/
lemma cmPhi_curve_preserved (X Y Z beta b : R) (hbeta : beta ^ 3 = 1)
    (hcurve : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    Y ^ 2 = (beta * X) ^ 3 + b * Z ^ 6 := by
  calc
    Y ^ 2 = X ^ 3 + b * Z ^ 6 := hcurve
    _ = (beta * X) ^ 3 + b * Z ^ 6 := by rw [mul_pow, hbeta, one_mul]

/--
`ECDLP.R388J0.H3`: Co-Z conjugate addition gap, exact `phi`-invariance of the
rescaled coordinates, and projective `phi`-commutativity of `ZADDC`.
-/
theorem H3 (X1 X2 Y1 Y2 Z beta : R) (hbeta : beta ^ 3 = 1) :
    let W1 := cozW1 X1 X2
    let W2 := cozW2 X1 X2
    let A1 := cozA1 X1 X2 Y1
    let X3p := zaddcXPlus X1 X2 Y1 Y2
    let Y3p := zaddcYPlus X1 X2 Y1 Y2
    let X3m := zaddcXMinus X1 X2 Y1 Y2
    let Y3m := zaddcYMinus X1 X2 Y1 Y2
    let Z3 := zaddcZ3 X1 X2 Z
    -- conjugate-addition gap
    (X3m - X3p = 4 * Y1 * Y2) ∧
    -- exact phi-invariance of W1, W2, A1
    (cozW1 (beta * X1) (beta * X2) = W1) ∧
    (cozW2 (beta * X1) (beta * X2) = W2) ∧
    (cozA1 (beta * X1) (beta * X2) Y1 = A1) ∧
    -- exact phi-invariance of the four output coordinates
    (zaddcXPlus (beta * X1) (beta * X2) Y1 Y2 = X3p) ∧
    (zaddcYPlus (beta * X1) (beta * X2) Y1 Y2 = Y3p) ∧
    (zaddcXMinus (beta * X1) (beta * X2) Y1 Y2 = X3m) ∧
    (zaddcYMinus (beta * X1) (beta * X2) Y1 Y2 = Y3m) ∧
    (zaddcZ3 (beta * X1) (beta * X2) Z = beta * Z3) ∧
    -- projective Jacobian equivalence for the sum:
    -- (X3p : Y3p : beta * Z3) ~ (beta * X3p : Y3p : Z3)
    (X3p * Z3 ^ 2 = (beta * X3p) * (beta * Z3) ^ 2) ∧
    (Y3p * Z3 ^ 3 = Y3p * (beta * Z3) ^ 3) ∧
    -- projective Jacobian equivalence for the conjugate:
    -- (X3m : Y3m : beta * Z3) ~ (beta * X3m : Y3m : Z3)
    (X3m * Z3 ^ 2 = (beta * X3m) * (beta * Z3) ^ 2) ∧
    (Y3m * Z3 ^ 3 = Y3m * (beta * Z3) ^ 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold zaddcXMinus zaddcXPlus
    ring
  · exact cozW1_phi X1 X2 beta hbeta
  · exact cozW2_phi X1 X2 beta hbeta
  · exact cozA1_phi X1 X2 Y1 beta hbeta
  · exact zaddcXPlus_phi X1 X2 Y1 Y2 beta hbeta
  · exact zaddcYPlus_phi X1 X2 Y1 Y2 beta hbeta
  · exact zaddcXMinus_phi X1 X2 Y1 Y2 beta hbeta
  · exact zaddcYMinus_phi X1 X2 Y1 Y2 beta hbeta
  · exact zaddcZ3_phi X1 X2 Z beta
  · unfold zaddcXPlus
    calc
      ((Y2 - Y1) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2) *
            zaddcZ3 X1 X2 Z ^ 2
          = beta ^ 3 *
              (((Y2 - Y1) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2) *
                zaddcZ3 X1 X2 Z ^ 2) := by rw [hbeta, one_mul]
      _ = (beta * ((Y2 - Y1) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2)) *
            (beta * zaddcZ3 X1 X2 Z) ^ 2 := by ring
  · unfold zaddcYPlus
    calc
      ((Y2 - Y1) * (cozW1 X1 X2 -
            ((Y2 - Y1) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2)) -
            cozA1 X1 X2 Y1) * zaddcZ3 X1 X2 Z ^ 3
          = beta ^ 3 *
              (((Y2 - Y1) * (cozW1 X1 X2 -
                  ((Y2 - Y1) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2)) -
                  cozA1 X1 X2 Y1) * zaddcZ3 X1 X2 Z ^ 3) := by
            rw [hbeta, one_mul]
      _ = ((Y2 - Y1) * (cozW1 X1 X2 -
              ((Y2 - Y1) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2)) -
              cozA1 X1 X2 Y1) * (beta * zaddcZ3 X1 X2 Z) ^ 3 := by ring
  · unfold zaddcXMinus
    calc
      ((Y1 + Y2) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2) *
            zaddcZ3 X1 X2 Z ^ 2
          = beta ^ 3 *
              (((Y1 + Y2) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2) *
                zaddcZ3 X1 X2 Z ^ 2) := by rw [hbeta, one_mul]
      _ = (beta * ((Y1 + Y2) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2)) *
            (beta * zaddcZ3 X1 X2 Z) ^ 2 := by ring
  · unfold zaddcYMinus
    calc
      (-(Y1 + Y2) * (cozW1 X1 X2 -
            ((Y1 + Y2) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2)) -
            cozA1 X1 X2 Y1) * zaddcZ3 X1 X2 Z ^ 3
          = beta ^ 3 *
              ((-(Y1 + Y2) * (cozW1 X1 X2 -
                  ((Y1 + Y2) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2)) -
                  cozA1 X1 X2 Y1) * zaddcZ3 X1 X2 Z ^ 3) := by
            rw [hbeta, one_mul]
      _ = (-(Y1 + Y2) * (cozW1 X1 X2 -
              ((Y1 + Y2) ^ 2 - cozW1 X1 X2 - cozW2 X1 X2)) -
              cozA1 X1 X2 Y1) * (beta * zaddcZ3 X1 X2 Z) ^ 3 := by ring

end ECDLP.R388J0
