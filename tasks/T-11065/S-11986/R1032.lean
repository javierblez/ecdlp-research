import Mathlib.Tactic

namespace ECDLP
namespace R1032

/-! # R1032 Step 1: $a=0$ Co-$Z$ Jacobian `ZADDU` $\phi$-equivariance (`ECDLP.R1032.H1`)

Family parameters: $E_b/\mathbb{F}_p : y^2 = x^3 + b$ ($a=0$,
$b\in\mathbb{F}_p^*$) over pseudo-Mersenne primes $p>3$, with prime order
$r=\#E_b(\mathbb{F}_p)>3$, cofactor $h=1$, and order-$3$ endomorphism
$\phi(x,y)=(\beta x,y)$ where $\beta^2+\beta+1=0$ (hence $\beta^3=1$).

Meloni Co-$Z$ Jacobian `ZADDU` on shared-$Z$ points $(X_1,Y_1,Z)$ and
$(X_2,Y_2,Z)$:
`C = (X2-X1)^2`, `W1 = X1*C`, `W2 = X2*C`, `D = (Y2-Y1)^2`,
`A1 = Y1*(W2-W1)`, `X3 = D-W1-W2`,
`Y3 = (Y2-Y1)*(W1-X3)-A1`, `Z3 = Z*(X2-X1)`.

Under scaling $(X_1,X_2)\mapsto(\beta X_1,\beta X_2)$ (keeping $Y_1,Y_2,Z$),
the theorem proves:
  `C' = beta^2*C`, `W1'=W1`, `W2'=W2`, `X3'=X3`, `Y3'=Y3`,
  `Z3'=beta*Z3`.
It also proves the resulting Jacobian weighted-projective equivalence
`(beta*X3, Y3, Z3) ~ (X3, Y3, beta*Z3)` via `beta^3=1`.
-/

section CoZ

variable {R : Type*} [CommRing R]

def cozC (X1 X2 : R) : R := (X2 - X1) ^ 2
def cozW1 (X1 X2 : R) : R := X1 * cozC X1 X2
def cozW2 (X1 X2 : R) : R := X2 * cozC X1 X2
def cozD (Y1 Y2 : R) : R := (Y2 - Y1) ^ 2
def cozA1 (X1 X2 Y1 : R) : R := Y1 * (cozW2 X1 X2 - cozW1 X1 X2)
def cozX3 (X1 X2 Y1 Y2 : R) : R :=
  cozD Y1 Y2 - cozW1 X1 X2 - cozW2 X1 X2
def cozY3 (X1 X2 Y1 Y2 : R) : R :=
  (Y2 - Y1) * (cozW1 X1 X2 - cozX3 X1 X2 Y1 Y2) - cozA1 X1 X2 Y1
def cozZ3 (X1 X2 Z : R) : R := Z * (X2 - X1)

/-- Combined `ECDLP.R1032.H1`: Co-$Z$ `ZADDU` equivariance under
$(X_1,X_2)\mapsto(\beta X_1,\beta X_2)$. -/
theorem H1 (β X1 X2 Y1 Y2 Z : R) (hβ : β ^ 2 + β + 1 = 0) :
    cozC (β * X1) (β * X2) = β ^ 2 * cozC X1 X2 ∧
    cozW1 (β * X1) (β * X2) = cozW1 X1 X2 ∧
    cozW2 (β * X1) (β * X2) = cozW2 X1 X2 ∧
    cozX3 (β * X1) (β * X2) Y1 Y2 = cozX3 X1 X2 Y1 Y2 ∧
    cozY3 (β * X1) (β * X2) Y1 Y2 = cozY3 X1 X2 Y1 Y2 ∧
    cozZ3 (β * X1) (β * X2) Z = β * cozZ3 X1 X2 Z := by
  have hβ3 : β ^ 3 = 1 := by
    have h : (β - 1) * (β ^ 2 + β + 1) = 0 := by rw [hβ, mul_zero]
    have hEq : (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
    rw [hEq] at h
    exact sub_eq_zero.mp h
  have hCβ : (β * X2 - β * X1) ^ 2 = β ^ 2 * (X2 - X1) ^ 2 := by ring
  have hW1β : (β * X1) * ((β * X2 - β * X1) ^ 2) =
      X1 * (X2 - X1) ^ 2 := by
    rw [hCβ]
    calc
      (β * X1) * (β ^ 2 * (X2 - X1) ^ 2)
          = β ^ 3 * (X1 * (X2 - X1) ^ 2) := by ring
      _ = X1 * (X2 - X1) ^ 2 := by rw [hβ3]; ring
  have hW2β : (β * X2) * ((β * X2 - β * X1) ^ 2) =
      X2 * (X2 - X1) ^ 2 := by
    rw [hCβ]
    calc
      (β * X2) * (β ^ 2 * (X2 - X1) ^ 2)
          = β ^ 3 * (X2 * (X2 - X1) ^ 2) := by ring
      _ = X2 * (X2 - X1) ^ 2 := by rw [hβ3]; ring
  have hA1β : Y1 * ((β * X2) * ((β * X2 - β * X1) ^ 2) -
      (β * X1) * ((β * X2 - β * X1) ^ 2)) =
      Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2) := by
    rw [hW1β, hW2β]
  have hX3β : (Y2 - Y1) ^ 2 - (β * X1) * ((β * X2 - β * X1) ^ 2) -
      (β * X2) * ((β * X2 - β * X1) ^ 2) =
      (Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2 := by
    rw [hW1β, hW2β]
  have hY3β :
      (Y2 - Y1) * ((β * X1) * ((β * X2 - β * X1) ^ 2) -
        ((Y2 - Y1) ^ 2 - (β * X1) * ((β * X2 - β * X1) ^ 2) -
          (β * X2) * ((β * X2 - β * X1) ^ 2))) -
        Y1 * ((β * X2) * ((β * X2 - β * X1) ^ 2) -
          (β * X1) * ((β * X2 - β * X1) ^ 2)) =
      (Y2 - Y1) * (X1 * (X2 - X1) ^ 2 -
        ((Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2)) -
        Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2) := by
    rw [hX3β, hW1β, hW2β]
  have hZ3β : Z * (β * X2 - β * X1) = β * (Z * (X2 - X1)) := by ring
  simp only [cozC, cozW1, cozW2, cozX3, cozY3, cozZ3, cozD, cozA1]
  exact ⟨hCβ, hW1β, hW2β, hX3β, hY3β, hZ3β⟩

/-- Weighted-projective Jacobian equivalence:
`(beta*X3, Y3, Z3)` and `(X3, Y3, beta*Z3)` define the same Jacobian point
when `beta^3 = 1`. -/
theorem H1_jacobian_equivariance (β X3 Y3 Z3 : R) (hβ3 : β ^ 3 = 1) :
    (β * X3) * (β * Z3) ^ 2 = X3 * Z3 ^ 2 ∧
      Y3 * (β * Z3) ^ 3 = Y3 * Z3 ^ 3 := by
  constructor
  · calc
      (β * X3) * (β * Z3) ^ 2 = β ^ 3 * (X3 * Z3 ^ 2) := by ring
      _ = X3 * Z3 ^ 2 := by rw [hβ3]; ring
  · calc
      Y3 * (β * Z3) ^ 3 = β ^ 3 * (Y3 * Z3 ^ 3) := by ring
      _ = Y3 * Z3 ^ 3 := by rw [hβ3]; ring

/-- `main` wrapper for `H1` plus Jacobian equivalence. -/
theorem main (β X1 X2 Y1 Y2 Z : R) (hβ : β ^ 2 + β + 1 = 0) :
    cozC (β * X1) (β * X2) = β ^ 2 * cozC X1 X2 ∧
    cozW1 (β * X1) (β * X2) = cozW1 X1 X2 ∧
    cozW2 (β * X1) (β * X2) = cozW2 X1 X2 ∧
    cozX3 (β * X1) (β * X2) Y1 Y2 = cozX3 X1 X2 Y1 Y2 ∧
    cozY3 (β * X1) (β * X2) Y1 Y2 = cozY3 X1 X2 Y1 Y2 ∧
    cozZ3 (β * X1) (β * X2) Z = β * cozZ3 X1 X2 Z :=
  H1 β X1 X2 Y1 Y2 Z hβ

end CoZ

end R1032
end ECDLP
