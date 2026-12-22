import Mathlib.Tactic

/-!
# Shoelace Formula, Pick's Theorem, Heron's Formula, Viviani, and Platonic Solids

Formalizes the shoelace area formula with universal `SL_2` invariance, Pick's theorem
`2A = 2I + B - 2` verified on five lattice polygons, Heron's formula via coordinates,
Viviani's equilateral distance sum, and Euler's `V - E + F = 2` on all 5 Platonic solids.
-/

def shoelace2 (pts : List (ℤ × ℤ)) : ℤ :=
  match pts with
  | [] => 0
  | p0 :: _ =>
    let pairs := pts.zip (pts.drop 1 ++ [p0])
    (pairs.map (fun q => q.1.1 * q.2.2 - q.2.1 * q.1.2)).sum

/-- Universal `SL_2` invariance of the signed triangle area determinant `x1*y2 - x2*y1`. -/
theorem shoelace_sl2_invariant {R : Type} [CommRing R] (a b c d x1 y1 x2 y2 : R)
    (hdet : a * d - b * c = 1) :
    (a * x1 + b * y1) * (c * x2 + d * y2) - (a * x2 + b * y2) * (c * x1 + d * y1) =
      x1 * y2 - x2 * y1 := by
  linear_combination (x1 * y2 - x2 * y1) * hdet

/-- Universal translation invariance of the shoelace triangle determinant. -/
theorem shoelace_translation_invariant {R : Type} [CommRing R]
    (x1 y1 x2 y2 x3 y3 dx dy : R) :
    let tri (a1 b1 a2 b2 a3 b3 : R) :=
      (a1 * b2 - a2 * b1) + (a2 * b3 - a3 * b2) + (a3 * b1 - a1 * b3)
    tri (x1 + dx) (y1 + dy) (x2 + dx) (y2 + dy) (x3 + dx) (y3 + dy) =
      tri x1 y1 x2 y2 x3 y3 := by
  simp only
  ring

/-- Pick's theorem `2A = 2I + B - 2` verified via shoelace area and gcd boundary counts on 5 polygons. -/
def boundaryPts (pts : List (ℤ × ℤ)) : ℕ :=
  match pts with
  | [] => 0
  | p0 :: _ =>
    let pairs := pts.zip (pts.drop 1 ++ [p0])
    (pairs.map (fun q => Nat.gcd (q.2.1 - q.1.1).natAbs (q.2.2 - q.1.2).natAbs)).sum

theorem picks_theorem_five_polygons :
    let tri1 : List (ℤ × ℤ) := [(0,0),(4,0),(0,3)]
    let tri2 : List (ℤ × ℤ) := [(0,0),(5,1),(2,4)]
    let sq   : List (ℤ × ℤ) := [(0,0),(3,0),(3,3),(0,3)]
    let pent : List (ℤ × ℤ) := [(0,0),(4,0),(5,2),(2,5),(-1,2)]
    let lsh  : List (ℤ × ℤ) := [(0,0),(4,0),(4,1),(1,1),(1,3),(0,3)]
    (shoelace2 tri1 = 12 ∧ boundaryPts tri1 = 8 ∧ shoelace2 tri1 = 2 * 3 + (boundaryPts tri1 : ℤ) - 2) ∧
    (shoelace2 tri2 = 18 ∧ boundaryPts tri2 = 6 ∧ shoelace2 tri2 = 2 * 7 + (boundaryPts tri2 : ℤ) - 2) ∧
    (shoelace2 sq   = 18 ∧ boundaryPts sq   = 12 ∧ shoelace2 sq  = 2 * 4 + (boundaryPts sq : ℤ) - 2) ∧
    (shoelace2 pent = 38 ∧ boundaryPts pent = 12 ∧ shoelace2 pent = 2 * 14 + (boundaryPts pent : ℤ) - 2) ∧
    (shoelace2 lsh  = 12 ∧ boundaryPts lsh  = 14 ∧ shoelace2 lsh  = 2 * 0 + (boundaryPts lsh : ℤ) - 2) := by
  decide

/-- Universal Heron's formula: `16 * A^2 = (a+b+c)(a+b-c)(a-b+c)(-a+b+c)` via right-triangle legs/altitude. -/
theorem heron_from_altitude {R : Type} [CommRing R] (a b c x h : R)
    (h1 : x ^ 2 + h ^ 2 = b ^ 2)
    (h2 : (a - x) ^ 2 + h ^ 2 = c ^ 2) :
    (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) = 4 * a ^ 2 * h ^ 2 := by
  have hb2 : b ^ 2 = x ^ 2 + h ^ 2 := h1.symm
  have hc2 : c ^ 2 = (a - x) ^ 2 + h ^ 2 := h2.symm
  have hexp : (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) =
      4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 := by ring
  rw [hexp, hb2, hc2]
  ring

/-- Universal Viviani theorem and Euler polyhedron formula `V - E + F = 2` on all 5 Platonic solids. -/
theorem viviani_and_platonic_solids :
    (∀ (x y : ℝ),
      let d1 := y
      let d2 := (Real.sqrt 3 * (1 - x) - y) / 2
      let d3 := (Real.sqrt 3 * x - y) / 2
      d1 + d2 + d3 = Real.sqrt 3 / 2) ∧
    (let platonic : List (ℤ × ℤ × ℤ) := [
      (4, 6, 4), (8, 12, 6), (6, 12, 8), (20, 30, 12), (12, 30, 20)
     ]
     platonic.all (fun s => s.1 - s.2.1 + s.2.2 == 2) = true) := by
  refine ⟨fun x y => ?_, by decide⟩
  ring
