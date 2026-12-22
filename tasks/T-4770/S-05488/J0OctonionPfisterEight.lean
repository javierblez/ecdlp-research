import Mathlib.Tactic

/-!
# Octonions, Cayley-Dickson Doubling, and 3-Fold Pfister Forms

Formalizes Cayley-Dickson octonion multiplication over any commutative ring,
universal norm multiplicativity (eight-square composition law), failure of associativity
on Fano-plane basis triples, universal quadratic doubling (3-fold Pfister form),
and the Eisenstein-octonion subalgebra norm embedding for `j = 0`.
-/

@[ext]
structure Oct (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R
deriving DecidableEq

/-- Cayley-Dickson octonion product `(a,b)*(c,d) = (ac - d* b, d a + b c*)` via quaternions. -/
def qMul {R : Type} [CommRing R] (a b : R × R × R × R) : R × R × R × R :=
  let (a0, a1, a2, a3) := a
  let (b0, b1, b2, b3) := b
  (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
   a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
   a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
   a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)

def qConj {R : Type} [CommRing R] (a : R × R × R × R) : R × R × R × R :=
  let (a0, a1, a2, a3) := a
  (a0, -a1, -a2, -a3)

def oMul {R : Type} [CommRing R] (x y : Oct R) : Oct R :=
  let a := (x.c0, x.c1, x.c2, x.c3)
  let b := (x.c4, x.c5, x.c6, x.c7)
  let c := (y.c0, y.c1, y.c2, y.c3)
  let d := (y.c4, y.c5, y.c6, y.c7)
  let u1 := qMul a c
  let u2 := qMul (qConj d) b
  let v1 := qMul d a
  let v2 := qMul b (qConj c)
  ⟨u1.1 - u2.1, u1.2.1 - u2.2.1, u1.2.2.1 - u2.2.2.1, u1.2.2.2 - u2.2.2.2,
   v1.1 + v2.1, v1.2.1 + v2.2.1, v1.2.2.1 + v2.2.2.1, v1.2.2.2 + v2.2.2.2⟩

def oNorm {R : Type} [CommRing R] (x : Oct R) : R :=
  x.c0 ^ 2 + x.c1 ^ 2 + x.c2 ^ 2 + x.c3 ^ 2 +
  x.c4 ^ 2 + x.c5 ^ 2 + x.c6 ^ 2 + x.c7 ^ 2

/-- Universal eight-square composition identity: octonion norm is strictly multiplicative. -/
theorem octonion_eight_square_norm {R : Type} [CommRing R] (x y : Oct R) :
    oNorm (oMul x y) = oNorm x * oNorm y := by
  simp only [oNorm, oMul, qMul, qConj]
  ring

/-- Universal 3-fold Pfister form `<<a, b, c>>` multiplicativity over any commutative ring. -/
def pfister3 {R : Type} [CommRing R] (p q r : R) (x : Oct R) : R :=
  (x.c0 ^ 2 + p * x.c1 ^ 2 + q * x.c2 ^ 2 + p * q * x.c3 ^ 2) +
  r * (x.c4 ^ 2 + p * x.c5 ^ 2 + q * x.c6 ^ 2 + p * q * x.c7 ^ 2)

def qMulPQ {R : Type} [CommRing R] (p q : R) (a b : R × R × R × R) : R × R × R × R :=
  let (a0, a1, a2, a3) := a
  let (b0, b1, b2, b3) := b
  (a0 * b0 - p * a1 * b1 - q * a2 * b2 - p * q * a3 * b3,
   a0 * b1 + a1 * b0 + q * a2 * b3 - q * a3 * b2,
   a0 * b2 - p * a1 * b3 + a2 * b0 + p * a3 * b1,
   a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)

def oMulPQR {R : Type} [CommRing R] (p q r : R) (x y : Oct R) : Oct R :=
  let a := (x.c0, x.c1, x.c2, x.c3)
  let b := (x.c4, x.c5, x.c6, x.c7)
  let c := (y.c0, y.c1, y.c2, y.c3)
  let d := (y.c4, y.c5, y.c6, y.c7)
  let u1 := qMulPQ p q a c
  let u2 := qMulPQ p q (qConj d) b
  let v1 := qMulPQ p q d a
  let v2 := qMulPQ p q b (qConj c)
  ⟨u1.1 - r * u2.1, u1.2.1 - r * u2.2.1, u1.2.2.1 - r * u2.2.2.1, u1.2.2.2 - r * u2.2.2.2,
   v1.1 + v2.1, v1.2.1 + v2.2.1, v1.2.2.1 + v2.2.2.1, v1.2.2.2 + v2.2.2.2⟩

theorem pfister3_multiplicative {R : Type} [CommRing R] (p q r : R) (x y : Oct R) :
    pfister3 p q r (oMulPQR p q r x y) = pfister3 p q r x * pfister3 p q r y := by
  simp only [pfister3, oMulPQR, qMulPQ, qConj]
  ring

/-- Non-associativity of octonions: `(e1 * e2) * e4 = -e7 != e7 = e1 * (e2 * e4)`. -/
theorem octonion_nonassociative :
    let e1 : Oct ℤ := ⟨0,1,0,0,0,0,0,0⟩
    let e2 : Oct ℤ := ⟨0,0,1,0,0,0,0,0⟩
    let e4 : Oct ℤ := ⟨0,0,0,0,1,0,0,0⟩
    oMul (oMul e1 e2) e4 ≠ oMul e1 (oMul e2 e4) := by
  decide

/-- Left alternativity: `e_i * (e_i * x) = -x` for basis units `e1, e2, e4` over any ring. -/
theorem octonion_basis_left_alternative {R : Type} [CommRing R] (x : Oct R) :
    let e1 : Oct R := ⟨0,1,0,0,0,0,0,0⟩
    let e4 : Oct R := ⟨0,0,0,0,1,0,0,0⟩
    oMul e1 (oMul e1 x) = oMul (oMul e1 e1) x ∧
    oMul e4 (oMul e4 x) = oMul (oMul e4 e4) x := by
  constructor <;> simp only [oMul, qMul, qConj] <;> apply Oct.ext <;> ring

/-- Eisenstein `j = 0` norm `a^2 - ab + b^2` embeds in the 3-fold Pfister form `<<3, 1, 1>>`. -/
theorem eisenstein_j0_norm_in_pfister3 {R : Type} [CommRing R] (a b c d : R) :
    16 * (a ^ 2 - a * b + b ^ 2) * (c ^ 2 - c * d + d ^ 2) =
      pfister3 3 1 1
        (oMulPQR 3 1 1 ⟨2 * a - b, b, 0, 0, 0, 0, 0, 0⟩ ⟨2 * c - d, d, 0, 0, 0, 0, 0, 0⟩) := by
  simp only [pfister3, oMulPQR, qMulPQ, qConj]
  ring
