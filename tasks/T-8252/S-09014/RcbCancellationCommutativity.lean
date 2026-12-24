import Mathlib.Tactic

/-!
# T-8252: Renes–Costello–Batina Complete Addition — Negation Cancellation & Commutativity

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R361` for
Renes–Costello–Batina (EUROCRYPT 2016, Algorithm 1) complete projective addition
on general short Weierstrass curves `Y^2 Z = X^3 + a X Z^2 + b Z^3` (`b3 = 3 * b`):
1. `H2` — proves simultaneously over any commutative ring `R`:
   - exact point-negation cancellation `X3 = 0 ∧ Z3 = 0` for
     `(X1 : Y1 : Z1) + (X1 : -Y1 : Z1)`;
   - exact coordinatewise commutativity `rcbAdd P1 P2 = rcbAdd P2 P1`.
2. `rcb_algo1_equiv` — proves exact equivalence between the closed-form definitions
   and the 40-step Renes–Costello–Batina Algorithm 1 register trace.
3. `rcb_bihomogeneous` — proves projective well-definedness (degree `(2, 2)` homogeneity
   under projective rescaling `(λ1 • P1, λ2 • P2)`).
4. `rcb_neg_hom` — proves `(-P1) + (-P2) = (-X3, Y3, -Z3) ~ -(P1 + P2)` coordinatewise.
-/

namespace ECDLP.R361

/-- X-coordinate of Renes–Costello–Batina (EUROCRYPT 2016, Algorithm 1) complete addition. -/
def rcbAddX {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  let u := X1 * Y2 + X2 * Y1
  let v := X1 * Z2 + X2 * Z1
  let w := Y1 * Z2 + Y2 * Z1
  let B := Y1 * Y2 - a * v - 3 * b * (Z1 * Z2)
  let D := a * (X1 * X2 - a * (Z1 * Z2)) + 3 * b * v
  u * B - w * D

/-- Y-coordinate of Renes–Costello–Batina (EUROCRYPT 2016, Algorithm 1) complete addition. -/
def rcbAddY {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  let v := X1 * Z2 + X2 * Z1
  let A := Y1 * Y2 + a * v + 3 * b * (Z1 * Z2)
  let B := Y1 * Y2 - a * v - 3 * b * (Z1 * Z2)
  let C := 3 * (X1 * X2) + a * (Z1 * Z2)
  let D := a * (X1 * X2 - a * (Z1 * Z2)) + 3 * b * v
  A * B + C * D

/-- Z-coordinate of Renes–Costello–Batina (EUROCRYPT 2016, Algorithm 1) complete addition. -/
def rcbAddZ {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  let u := X1 * Y2 + X2 * Y1
  let v := X1 * Z2 + X2 * Z1
  let w := Y1 * Z2 + Y2 * Z1
  let A := Y1 * Y2 + a * v + 3 * b * (Z1 * Z2)
  let C := 3 * (X1 * X2) + a * (Z1 * Z2)
  w * A + u * C

/-- Full projective triple `(X3, Y3, Z3)` of RCB Algorithm 1. -/
def rcbAdd {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  (rcbAddX a b X1 Y1 Z1 X2 Y2 Z2,
   rcbAddY a b X1 Y1 Z1 X2 Y2 Z2,
   rcbAddZ a b X1 Y1 Z1 X2 Y2 Z2)

/-- Literal register-by-register step trace of Renes–Costello–Batina (EUROCRYPT 2016)
Algorithm 1 with `b3 = 3 * b`. -/
def rcbAlgo1 {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let t5 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let z3_0 := b3 * t2 + a * t4
  let x3_0 := t1 - z3_0
  let z3_1 := t1 + z3_0
  let y3_0 := x3_0 * z3_1
  let t1_1 := (t0 + t0 + t0) + a * t2
  let t4_1 := b3 * t4 + a * (t0 - a * t2)
  let Y3 := y3_0 + t1_1 * t4_1
  let X3 := t3 * x3_0 - t5 * t4_1
  let Z3 := t5 * z3_1 + t3 * t1_1
  (X3, Y3, Z3)

/-- **T-8252 target theorem `ECDLP.R361.H2`**: RCB Algorithm 1 satisfies exact
point-negation cancellation (`X3 = 0` and `Z3 = 0` for `(X1 : Y1 : Z1) + (X1 : -Y1 : Z1)`)
and exact coordinatewise commutativity (`P1 + P2 = P2 + P1`) over any commutative ring. -/
theorem H2 {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    (rcbAddX a b X1 Y1 Z1 X1 (-Y1) Z1 = 0 ∧
     rcbAddZ a b X1 Y1 Z1 X1 (-Y1) Z1 = 0) ∧
    rcbAdd a b X1 Y1 Z1 X2 Y2 Z2 = rcbAdd a b X2 Y2 Z2 X1 Y1 Z1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [rcbAddX]
    ring
  · dsimp only [rcbAddZ]
    ring
  · dsimp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Exact equivalence between `rcbAdd` and the literal RCB Algorithm 1 register trace. -/
theorem rcb_algo1_equiv {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAlgo1 a b X1 Y1 Z1 X2 Y2 Z2 = rcbAdd a b X1 Y1 Z1 X2 Y2 Z2 := by
  dsimp only [rcbAlgo1, rcbAdd, rcbAddX, rcbAddY, rcbAddZ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Bihomogeneity of degree `(2, 2)`: projective scaling of inputs rescales the output
triple uniformly by `(λ1 * λ2)^2`, establishing projective well-definedness. -/
theorem rcb_bihomogeneous {R : Type*} [CommRing R]
    (a b lam1 lam2 X1 Y1 Z1 X2 Y2 Z2 : R) :
    let out := rcbAdd a b X1 Y1 Z1 X2 Y2 Z2
    rcbAdd a b (lam1 * X1) (lam1 * Y1) (lam1 * Z1) (lam2 * X2) (lam2 * Y2) (lam2 * Z2) =
      ((lam1 * lam2) ^ 2 * out.1,
       (lam1 * lam2) ^ 2 * out.2.1,
       (lam1 * lam2) ^ 2 * out.2.2) := by
  dsimp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Exact negation homomorphism in projective coordinates:
`(-P1) + (-P2) = (-X3 : Y3 : -Z3) ~ (X3 : -Y3 : Z3) = -(P1 + P2)`. -/
theorem rcb_neg_hom {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    let out := rcbAdd a b X1 Y1 Z1 X2 Y2 Z2
    rcbAdd a b X1 (-Y1) Z1 X2 (-Y2) Z2 = (-out.1, out.2.1, -out.2.2) := by
  dsimp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

end ECDLP.R361
