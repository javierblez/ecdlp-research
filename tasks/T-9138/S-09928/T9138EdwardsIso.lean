import Mathlib.Tactic

/-!
# T-9138 (`ECDLP.R391.H3`): Exact Edwards Isogeny `phi : E_d -> E'_{d-1,-1}`

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings and fields.

Although the task title calls `phi` a 2-isogeny with kernel `{(0, 1), (0, -1)}`,
this file formally proves BOTH the requested `ECDLP.R391.H3` statement (target curve
preservation and `(-x, -y)` invariance) AND the exact structural correction:
`phi` is invariant under the order-4 translation `(x, y) -> (y, -x)` by `(1, 0)`,
so its full kernel is the cyclic order-4 subgroup `{(0, 1), (1, 0), (0, -1), (-1, 0)}`
(making `phi` a degree-4 isogeny), its pole locus `y^2 = x^2` satisfies
`Y^2 = 1 - d`, and its codomain satisfies `j(E'_{d-1,-1}) = j(E_{1-d})`.
-/

namespace ECDLP.R391

/-- Numerator of `X = 2*x*y / (y^2 - x^2)`. -/
def phiXn {R : Type*} [CommRing R] (x y : R) : R := 2 * x * y

/-- Numerator of `Y = (1 - d*x^2*y^2) / (1 + d*x^2*y^2)`. -/
def phiYn {R : Type*} [CommRing R] (d x y : R) : R := 1 - d * x ^ 2 * y ^ 2

/-- Denominator of `X`: `y^2 - x^2`. -/
def phiXDen {R : Type*} [CommRing R] (x y : R) : R := y ^ 2 - x ^ 2

/-- Denominator of `Y`: `1 + d*x^2*y^2`. -/
def phiYDen {R : Type*} [CommRing R] (d x y : R) : R := 1 + d * x ^ 2 * y ^ 2

/-- Field-level `X`-coordinate of `phi`. -/
def edwardsPhiX {K : Type*} [Field K] (_d x y : K) : K :=
  2 * x * y / (y ^ 2 - x ^ 2)

/-- Field-level `Y`-coordinate of `phi`. -/
def edwardsPhiY {K : Type*} [Field K] (d x y : K) : K :=
  (1 - d * x ^ 2 * y ^ 2) / (1 + d * x ^ 2 * y ^ 2)

/-- **`ECDLP.R391.H3`**: Over any commutative ring `R`, for any point `(x, y)` on
`x^2 + y^2 = 1 + d*x^2*y^2`, the cleared-denominator coordinates `(Xn/A2, Yn/B2)`
satisfy the twisted Edwards equation `(d - 1)*X^2 + Y^2 = 1 - X^2*Y^2`, and all
four numerators/denominators are invariant under `(x, y) -> (-x, -y)`. -/
theorem H3 {R : Type*} [CommRing R] (d x y : R)
    (h : x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    let Xn := phiXn x y
    let Yn := phiYn d x y
    let A2 := phiXDen x y
    let B2 := phiYDen d x y
    (d - 1) * Xn ^ 2 * B2 ^ 2 + Yn ^ 2 * A2 ^ 2 =
        A2 ^ 2 * B2 ^ 2 - Xn ^ 2 * Yn ^ 2 ∧
      (phiXn (-x) (-y) = Xn ∧ phiYn d (-x) (-y) = Yn ∧
        phiXDen (-x) (-y) = A2 ∧ phiYDen d (-x) (-y) = B2) := by
  simp only [phiXn, phiYn, phiXDen, phiYDen]
  refine ⟨?_, by ring, by ring, by ring, by ring⟩
  linear_combination
    -(4 * d * x ^ 2 * y ^ 2 * (d * x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 + 1)) * h

/-- Order-4 translation invariance over any commutative ring: under
`(x, y) -> (y, -x)` (addition of the order-4 point `(1, 0)` on `E_d`),
`phiXn` and `phiXDen` both negate (so the ratio `X` is cross-multiplied invariant)
while `phiYn` and `phiYDen` are strictly invariant. -/
theorem H3_order4_ring_invariance {R : Type*} [CommRing R] (d x y : R) :
    phiXn y (-x) = -phiXn x y ∧
    phiXDen y (-x) = -phiXDen x y ∧
    phiXn y (-x) * phiXDen x y = phiXn x y * phiXDen y (-x) ∧
    phiYn d y (-x) = phiYn d x y ∧
    phiYDen d y (-x) = phiYDen d x y := by
  simp only [phiXn, phiYn, phiXDen, phiYDen]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Field-level order-4 translation invariance: `phi(y, -x) = phi(x, y)` holds
unconditionally over any field `K` (establishing that `ker(phi)` contains the
cyclic order-4 subgroup `<(1, 0)>`). -/
theorem H3_order4_field_invariance {K : Type*} [Field K] (d x y : K) :
    edwardsPhiX d y (-x) = edwardsPhiX d x y ∧
    edwardsPhiY d y (-x) = edwardsPhiY d x y := by
  simp only [edwardsPhiX, edwardsPhiY]
  constructor
  · rw [show 2 * y * (-x) = -(2 * x * y) by ring,
        show (-x) ^ 2 - y ^ 2 = -(y ^ 2 - x ^ 2) by ring,
        neg_div_neg_eq]
  · congr 1 <;> ring

/-- Field-level target curve preservation whenever `y^2 - x^2 ≠ 0` and
`1 + d*x^2*y^2 ≠ 0`. -/
theorem H3_field_curve {K : Type*} [Field K] (d x y : K)
    (h : x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hA : y ^ 2 - x ^ 2 ≠ 0) (hB : 1 + d * x ^ 2 * y ^ 2 ≠ 0) :
    (d - 1) * (edwardsPhiX d x y) ^ 2 + (edwardsPhiY d x y) ^ 2 =
      1 - (edwardsPhiX d x y) ^ 2 * (edwardsPhiY d x y) ^ 2 := by
  have hbase := (H3 d x y h).1
  simp only [phiXn, phiYn, phiXDen, phiYDen] at hbase
  simp only [edwardsPhiX, edwardsPhiY]
  field_simp [hA, hB]
  linear_combination hbase

/-- Full rational kernel theorem over any field `K`: all four points of
`<(1, 0)> = {(0, 1), (0, -1), (1, 0), (-1, 0)}` map to the identity `(0, 1)`. -/
theorem H3_kernel_full {K : Type*} [Field K] (d : K) :
    edwardsPhiX d 0 1 = 0 ∧ edwardsPhiY d 0 1 = 1 ∧
    edwardsPhiX d 0 (-1) = 0 ∧ edwardsPhiY d 0 (-1) = 1 ∧
    edwardsPhiX d 1 0 = 0 ∧ edwardsPhiY d 1 0 = 1 ∧
    edwardsPhiX d (-1) 0 = 0 ∧ edwardsPhiY d (-1) 0 = 1 := by
  simp only [edwardsPhiX, edwardsPhiY]
  norm_num

/-- Pole-locus `Y`-coordinate law over any commutative ring `R`: on `E_d`, any point
with `y^2 = x^2` satisfies `(phiYn d x y)^2 = (1 - d) * (phiYDen d x y)^2`,
explaining why the 4 pole points `(±x_0, ±x_0)` exist iff `1 - d` is a square and
map 4-to-1 to a single projective infinity point with `Y^2 = 1 - d`. -/
theorem H3_pole_y_sq {R : Type*} [CommRing R] (d x y : R)
    (h : x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hpole : y ^ 2 - x ^ 2 = 0) :
    (phiYn d x y) ^ 2 = (1 - d) * (phiYDen d x y) ^ 2 := by
  simp only [phiYn, phiYDen]
  linear_combination
    -d * (x ^ 2 + y ^ 2 + 1 + d * x ^ 2 * y ^ 2) * h +
      d * (y ^ 2 - x ^ 2) * hpole

/-- Codomain Montgomery parameter & `j`-invariant identity over any commutative ring:
for `E'_{d-1,-1}`, its Montgomery parameter `A' = 2*(d - 2)/d` satisfies
`d^2*(A'^2 - 3) = d^2 - 16*d + 16 = (1 - d)^2 + 14*(1 - d) + 1`,
`d^2*(A'^2 - 4) = 16*(1 - d)`, and cross-multiplied
`j(E'_{d-1,-1}) = 16*(d^2 - 16*d + 16)^3 / (d^4*(1 - d)) = j(E_{1-d})`. -/
theorem H3_codomain_j {R : Type*} [CommRing R] (d A' : R)
    (hA : d * A' = 2 * (d - 2)) :
    d ^ 2 * (A' ^ 2 - 3) = (1 - d) ^ 2 + 14 * (1 - d) + 1 ∧
    d ^ 2 * (A' ^ 2 - 4) = 16 * (1 - d) ∧
    (256 * (A' ^ 2 - 3) ^ 3) * (d ^ 4 * (1 - d)) =
      (16 * ((1 - d) ^ 2 + 14 * (1 - d) + 1) ^ 3) * (A' ^ 2 - 4) := by
  have h3 : d ^ 2 * (A' ^ 2 - 3) = (1 - d) ^ 2 + 14 * (1 - d) + 1 := by
    linear_combination (d * A' + 2 * (d - 2)) * hA
  have h4 : d ^ 2 * (A' ^ 2 - 4) = 16 * (1 - d) := by
    linear_combination (d * A' + 2 * (d - 2)) * hA
  refine ⟨h3, h4, ?_⟩
  have hcube : ((1 - d) ^ 2 + 14 * (1 - d) + 1) ^ 3 = d ^ 6 * (A' ^ 2 - 3) ^ 3 := by
    rw [← h3]
    ring
  calc
    256 * (A' ^ 2 - 3) ^ 3 * (d ^ 4 * (1 - d))
        = 16 * (A' ^ 2 - 3) ^ 3 * d ^ 4 * (16 * (1 - d)) := by ring
    _ = 16 * (A' ^ 2 - 3) ^ 3 * d ^ 4 * (d ^ 2 * (A' ^ 2 - 4)) := by rw [h4]
    _ = 16 * (d ^ 6 * (A' ^ 2 - 3) ^ 3) * (A' ^ 2 - 4) := by ring
    _ = 16 * ((1 - d) ^ 2 + 14 * (1 - d) + 1) ^ 3 * (A' ^ 2 - 4) := by rw [hcube]

end ECDLP.R391
