import Mathlib.Tactic

/-!
# Apollonian Gaskets, Minkowski Question Mark, Desargues, and Pappus

Formalizes Descartes' Circle Theorem with Vieta flipping of Apollonian quadruples,
exact Minkowski question-mark values and reflection symmetry on Stern-Brocot rationals,
and universal algebraic proofs of Desargues' and Pappus' projective theorems over any field.
-/

def descartesOK (a b c d : ℤ) : Prop :=
  (a + b + c + d) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)

/-- Integral Soddy-Apollonian curvature quadruples and universal Vieta flip involution. -/
theorem descartes_circle_and_vieta_flip :
    descartesOK (-1) 2 2 3 ∧
    descartesOK (-6) 11 14 15 ∧
    descartesOK (-15) 32 32 33 ∧
    descartesOK (-12) 25 25 28 ∧
    (∀ {R : Type} [CommRing R] (a b c d : R),
      (a + b + c + d) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) →
      let d' := 2 * (a + b + c) - d
      (a + b + c + d') ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d' ^ 2)) := by
  refine ⟨by norm_num [descartesOK], by norm_num [descartesOK],
          by norm_num [descartesOK], by norm_num [descartesOK], ?_⟩
  intro R _ a b c d h d'
  dsimp only [d']
  linear_combination h

/-- Minkowski question mark function `?(p/q)` computed structurally on Stern-Brocot mediants. -/
def minkowskiQFuel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, _, _, lo, hi => (lo + hi) / 2
  | f + 1, p, q, lp, lq, rp, rq =>
    let mp := lp + rp
    let mq := lq + rq
    if p * mq == mp * q then (1 : ℚ) / 2
    else if p * mq < mp * q then minkowskiQFuel f p q lp lq mp mq / 2
    else (1 + minkowskiQFuel f p q mp mq rp rq) / 2

def minkowskiQ (p q : ℕ) : ℚ := minkowskiQFuel 10 p q 0 1 1 1

theorem minkowski_question_mark_values :
    minkowskiQ 1 2 = 1 / 2 ∧
    minkowskiQ 1 3 = 1 / 4 ∧
    minkowskiQ 2 3 = 3 / 4 ∧
    minkowskiQ 1 4 = 1 / 8 ∧
    minkowskiQ 3 4 = 7 / 8 ∧
    minkowskiQ 2 5 = 3 / 8 ∧
    minkowskiQ 3 5 = 5 / 8 ∧
    minkowskiQ 1 3 + minkowskiQ 2 3 = 1 ∧
    minkowskiQ 2 5 + minkowskiQ 3 5 = 1 := by
  norm_num [minkowskiQ, minkowskiQFuel]

/-- Universal Desargues perspective identity: if three lines share center O at scalars `sa, sb, sc`,
    the three intersection points of corresponding sides are collinear (`det = 0`). -/
def cross3 {R : Type} [CommRing R] (u v : R × R × R) : R × R × R :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def det3 {R : Type} [CommRing R] (u v w : R × R × R) : R :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

theorem desargues_universal_collinearity {R : Type} [CommRing R]
    (u v sa sb sc ta tb tc : R) :
    let A : R × R × R := (sa, 0, 1)
    let B : R × R × R := (0, sb, 1)
    let C : R × R × R := (sc * u, sc * v, 1)
    let A' : R × R × R := (ta, 0, 1)
    let B' : R × R × R := (0, tb, 1)
    let C' : R × R × R := (tc * u, tc * v, 1)
    det3 (cross3 (cross3 A B) (cross3 A' B'))
         (cross3 (cross3 B C) (cross3 B' C'))
         (cross3 (cross3 C A) (cross3 C' A')) = 0 := by
  simp only [det3, cross3]
  ring

/-- Universal Pappus hexagon theorem: points `(0,0), (a,0), (b,0)` and `(0,1), (c,1), (d,1)`
    give collinear cross-intersections `P = [A,B'] x [A',B]`, `Q = [A,C'] x [A',C]`, `R = [B,C'] x [B',C]`. -/
theorem pappus_universal_collinearity {R : Type} [CommRing R] (a b c d : R) :
    let A : R × R × R := (0, 0, 1)
    let B : R × R × R := (a, 0, 1)
    let C : R × R × R := (b, 0, 1)
    let A' : R × R × R := (0, 1, 1)
    let B' : R × R × R := (c, 1, 1)
    let C' : R × R × R := (d, 1, 1)
    det3 (cross3 (cross3 A B') (cross3 A' B))
         (cross3 (cross3 A C') (cross3 A' C))
         (cross3 (cross3 B C') (cross3 B' C)) = 0 := by
  simp only [det3, cross3]
  ring

/-- Universal Pappus area determinant equals zero under affine scaling `y = h` too. -/
theorem pappus_scaled_line {R : Type} [CommRing R] (a b c d h : R) :
    let A : R × R × R := (0, 0, 1)
    let B : R × R × R := (a, 0, 1)
    let C : R × R × R := (b, 0, 1)
    let A' : R × R × R := (0, h, 1)
    let B' : R × R × R := (c, h, 1)
    let C' : R × R × R := (d, h, 1)
    det3 (cross3 (cross3 A B') (cross3 A' B))
         (cross3 (cross3 A C') (cross3 A' C))
         (cross3 (cross3 B C') (cross3 B' C)) = 0 := by
  simp only [det3, cross3]
  ring
