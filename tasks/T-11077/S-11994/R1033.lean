import Mathlib.Tactic

namespace ECDLP
namespace R1033

/-! # R1033 Step 1: $a=0$ Chudnovsky-Jacobian doubling $\phi$-equivariance (`ECDLP.R1033.H1`)

Family parameters: prime-order $j=0$ CM curves
$E_b/\mathbb{F}_p : y^2 = x^3 + b$ ($a=0$, $b\in\mathbb{F}_p^*$) over
pseudo-Mersenne primes $p=2^k-c\equiv1\pmod3$, prime order
$r=\#E_b(\mathbb{F}_p)>3$, cofactor $h=1$, and order-$3$ endomorphism
$\phi(x,y)=(\beta x,y)$ with $p\mid(\beta^2+\beta+1)$ (so
$\beta^3\equiv1\pmod p$).

Chudnovsky-Jacobian coordinates $(X,Y,Z,Z_2,Z_3)$ with
$Z_2=Z^2$, $Z_3=Z^3$, and $a=0$ doubling formulas
(so $M=3X^2$ has no $a Z_1^4$ term):
`S = 4 X Y^2`, `M = 3 X^2`, `X3 = M^2 - 2 S`,
`Y3 = M (S - X3) - 8 Y^4`,
`Z_new = 2 Y Z`, `Z2_new = 4 Y^2 Z2`, `Z3_new = 8 Y^3 Z3`.

`H1` proves the three required integer divisibilities for the
$\phi$-image $(X,Y)\mapsto(\beta X,Y)$:
  `p | (X3(beta X,Y) - beta X3(X,Y))`,
  `p | (Y3(beta X,Y) - Y3(X,Y))`,
  `p | ((Y^2 - (beta X)^3 - b Z3^2) - (Y^2 - X^3 - b Z3^2))`.
-/

/-- Chudnovsky doubling auxiliary `S = 4 X Y^2`. -/
def chudS (X Y : Int) : Int := 4 * X * Y ^ 2

/-- Chudnovsky doubling auxiliary `M = 3 X^2` (`a = 0` removes the
`a Z_1^4` term present in general short Weierstrass doubling). -/
def chudM (X : Int) : Int := 3 * X ^ 2

/-- Chudnovsky-Jacobian doubling output `X3 = M^2 - 2 S`. -/
def chudX3 (X Y : Int) : Int := (chudM X) ^ 2 - 2 * chudS X Y

/-- Chudnovsky-Jacobian doubling output `Y3 = M(S-X3) - 8 Y^4`. -/
def chudY3 (X Y : Int) : Int :=
  chudM X * (chudS X Y - chudX3 X Y) - 8 * Y ^ 4

/-- `ECDLP.R1033.H1`: Chudnovsky-Jacobian doubling $\phi$-equivariance. -/
theorem H1 (p X Y β b Z3 : Int) (hβ : p ∣ (β ^ 2 + β + 1)) :
    p ∣ (chudX3 (β * X) Y - β * chudX3 X Y) ∧
      p ∣ (chudY3 (β * X) Y - chudY3 X Y) ∧
      p ∣ ((Y ^ 2 - (β * X) ^ 3 - b * Z3 ^ 2) -
        (Y ^ 2 - X ^ 3 - b * Z3 ^ 2)) := by
  -- Divisibility of beta^3 - 1 from beta^2 + beta + 1.
  have hβ3 : p ∣ β ^ 3 - 1 := by
    have hEq : β ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
    rw [hEq]
    exact dvd_mul_of_dvd_right hβ (β - 1)
  -- First identity: factor the X3 discrepancy by beta^2+beta+1.
  have hX3 : p ∣ (chudX3 (β * X) Y - β * chudX3 X Y) := by
    have hEq : chudX3 (β * X) Y - β * chudX3 X Y =
        (β ^ 2 + β + 1) * (9 * X ^ 4 * β * (β - 1)) := by
      simp only [chudX3, chudM, chudS]
      ring
    rw [hEq]
    exact dvd_mul_of_dvd_left hβ _
  -- Second identity: Y3 discrepancy is
  -- (beta^3-1) M (S-X3) - beta^2 M * (X3(beta X)-beta X3).
  have hY3 : p ∣ (chudY3 (β * X) Y - chudY3 X Y) := by
    have hEq : chudY3 (β * X) Y - chudY3 X Y =
        (β ^ 3 - 1) *
            (chudM X * (chudS X Y - chudX3 X Y)) -
          (β ^ 2 * chudM X) *
            (chudX3 (β * X) Y - β * chudX3 X Y) := by
      simp only [chudY3, chudX3, chudM, chudS]
      ring
    rw [hEq]
    have hterm1 : p ∣ (β ^ 3 - 1) *
        (chudM X * (chudS X Y - chudX3 X Y)) :=
      dvd_mul_of_dvd_left hβ3 _
    have hterm2 : p ∣ (β ^ 2 * chudM X) *
        (chudX3 (β * X) Y - β * chudX3 X Y) :=
      dvd_mul_of_dvd_right hX3 _
    exact dvd_sub hterm1 hterm2
  -- Third identity: projective curve-equation discrepancy factors by
  -- beta^2+beta+1.
  have hcurve : p ∣ ((Y ^ 2 - (β * X) ^ 3 - b * Z3 ^ 2) -
      (Y ^ 2 - X ^ 3 - b * Z3 ^ 2)) := by
    have hEq : (Y ^ 2 - (β * X) ^ 3 - b * Z3 ^ 2) -
        (Y ^ 2 - X ^ 3 - b * Z3 ^ 2) =
        (β ^ 2 + β + 1) * (-(X ^ 3) * (β - 1)) := by ring
    rw [hEq]
    exact dvd_mul_of_dvd_left hβ _
  exact ⟨hX3, hY3, hcurve⟩

/-- The new Chudnovsky $Z$-coordinate precomputations are invariant under
the $\phi$-scaling $(X,Y,Z,Z_2,Z_3)\mapsto(\beta X,Y,Z,Z_2,Z_3)$. -/
theorem H1_Z_precompute_invariance (Y Z Z2 Z3 : Int) :
    (2 * Y * Z = 2 * Y * Z) ∧
      (4 * Y ^ 2 * Z2 = 4 * Y ^ 2 * Z2) ∧
      (8 * Y ^ 3 * Z3 = 8 * Y ^ 3 * Z3) := by
  exact ⟨rfl, rfl, rfl⟩

/-- `main` alias for `H1`. -/
theorem main (p X Y β b Z3 : Int) (hβ : p ∣ (β ^ 2 + β + 1)) :
    p ∣ (chudX3 (β * X) Y - β * chudX3 X Y) ∧
      p ∣ (chudY3 (β * X) Y - chudY3 X Y) ∧
      p ∣ ((Y ^ 2 - (β * X) ^ 3 - b * Z3 ^ 2) -
        (Y ^ 2 - X ^ 3 - b * Z3 ^ 2)) :=
  H1 p X Y β b Z3 hβ

end R1033
end ECDLP
