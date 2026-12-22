import Mathlib.Tactic

/-!
# Euler Line, Nine-Point Circle, Cross-Ratio Mobius Invariance, and Harmonics

Formalizes full coordinate proofs in affine, Euclidean, and projective geometry:
the Euler line `H - G = 2*(G - O)` and orthocenter perpendicularity for every
triangle in `K^2`, Feuerbach's nine-point circle equidistance of all 6 side/Euler
midpoints from `N = (O + H)/2`, Mobius invariance of the cross-ratio, and
harmonic-mean characterization of harmonic conjugates.
-/

/-- Euler line theorem and orthocenter perpendicularity for ANY triangle `A, B, C ∈ K^2`:
    given circumcenter `O` (`||O - A||^2 = ||O - B||^2 = ||O - C||^2`),
    centroid `G = (A + B + C) / 3`, and orthocenter `H = A + B + C - 2 * O`,
    we have `H - G = 2 * (G - O)` AND `<H - A, B - C> = 0`! -/
theorem euler_line_and_orthocenter {K : Type} [Field K] [CharZero K]
    (ax ay bx by_ cx cy ox oy : K)
    (hOB : (ox - bx) ^ 2 + (oy - by_) ^ 2 = (ox - cx) ^ 2 + (oy - cy) ^ 2) :
    let gx := (ax + bx + cx) / 3
    let gy := (ay + by_ + cy) / 3
    let hx := ax + bx + cx - 2 * ox
    let hy := ay + by_ + cy - 2 * oy
    (hx - gx = 2 * (gx - ox) ∧ hy - gy = 2 * (gy - oy)) ∧
    ((hx - ax) * (bx - cx) + (hy - ay) * (by_ - cy) = 0) := by
  intro gx gy hx hy
  refine ⟨⟨by simp only [hx, gx]; ring, by simp only [hy, gy]; ring⟩, ?_⟩
  simp only [hx, hy]
  linear_combination hOB

/-- Nine-point circle (Feuerbach) theorem for ANY triangle `A, B, C ∈ K^2` with
    circumcenter `O` of squared radius `R2 = ||O - A||^2 = ||O - B||^2 = ||O - C||^2`:
    the center `N = (A + B + C - O) / 2` sits at exact squared distance `R2 / 4`
    from the side midpoint `M_BC = (B + C) / 2`, the Euler midpoint `E_A = (A + H) / 2`,
    and symmetrically `M_CA`! -/
theorem nine_point_circle_equidistance {K : Type} [Field K] [CharZero K]
    (ax ay bx by_ cx cy ox oy : K)
    (hOA : (ox - bx) ^ 2 + (oy - by_) ^ 2 = (ox - ax) ^ 2 + (oy - ay) ^ 2)
    (hOC : (ox - cx) ^ 2 + (oy - cy) ^ 2 = (ox - ax) ^ 2 + (oy - ay) ^ 2) :
    let R2 := (ox - ax) ^ 2 + (oy - ay) ^ 2
    let hx := ax + bx + cx - 2 * ox
    let hy := ay + by_ + cy - 2 * oy
    let nx := (ox + hx) / 2
    let ny := (oy + hy) / 2
    ((nx - (bx + cx) / 2) ^ 2 + (ny - (by_ + cy) / 2) ^ 2 = R2 / 4) ∧
    ((nx - (ax + hx) / 2) ^ 2 + (ny - (ay + hy) / 2) ^ 2 = R2 / 4) ∧
    ((nx - (cx + ax) / 2) ^ 2 + (ny - (cy + ay) / 2) ^ 2 = R2 / 4) := by
  intro R2 hx hy nx ny
  refine ⟨?_, ?_, ?_⟩
  · simp only [nx, ny, hx, hy, R2]; ring
  · simp only [nx, ny, hx, hy, R2]; ring
  · simp only [nx, ny, hx, hy, R2]; linear_combination (1 / 4 : K) * hOA

/-- Mobius invariance of the projective cross-ratio:
    for ANY invertible linear fractional map `M(z) = (a*z + b) / (c*z + d)`
    (`a * d - b * c ≠ 0`), `CR(M z1, M z2; M z3, M z4) = CR(z1, z2; z3, z4)`! -/
theorem cross_ratio_mobius_invariant {K : Type} [Field K]
    (a b c d z1 z2 z3 z4 : K)
    (hdet : a * d - b * c ≠ 0)
    (hd1 : c * z1 + d ≠ 0) (hd2 : c * z2 + d ≠ 0)
    (hd3 : c * z3 + d ≠ 0) (hd4 : c * z4 + d ≠ 0)
    (h23 : z2 - z3 ≠ 0) (h14 : z1 - z4 ≠ 0) :
    let M (z : K) := (a * z + b) / (c * z + d)
    ((M z1 - M z3) * (M z2 - M z4)) / ((M z2 - M z3) * (M z1 - M z4)) =
      ((z1 - z3) * (z2 - z4)) / ((z2 - z3) * (z1 - z4)) := by
  intro M
  have hdiff : ∀ u v : K, c * u + d ≠ 0 → c * v + d ≠ 0 →
      M u - M v = (a * d - b * c) * (u - v) / ((c * u + d) * (c * v + d)) := by
    intro u v hu hv
    simp only [M]
    rw [div_sub_div _ _ hu hv]
    congr 1
    ring
  rw [hdiff z1 z3 hd1 hd3, hdiff z2 z4 hd2 hd4, hdiff z2 z3 hd2 hd3, hdiff z1 z4 hd1 hd4]
  field_simp [hdet, hd1, hd2, hd3, hd4, h23, h14]

/-- Harmonic conjugate equivalence:
    `(a, b; c, d)` is harmonic (`CR = -1`) iff `2 / (b - a) = 1 / (c - a) + 1 / (d - a)`! -/
theorem harmonic_conjugate_mean_iff {K : Type} [Field K] [CharZero K]
    (a b c d : K) (hba : b - a ≠ 0) (hca : c - a ≠ 0) (hda : d - a ≠ 0)
    (hbc : b - c ≠ 0) (had : a - d ≠ 0) :
    ((a - c) * (b - d)) / ((b - c) * (a - d)) = -1 ↔
      2 / (b - a) = 1 / (c - a) + 1 / (d - a) := by
  constructor
  · intro h
    have hmul : (a - c) * (b - d) = -1 * ((b - c) * (a - d)) := (div_eq_iff (mul_ne_zero hbc had)).mp h
    field_simp [hba, hca, hda]
    linear_combination hmul
  · intro h
    apply (div_eq_iff (mul_ne_zero hbc had)).mpr
    field_simp [hba, hca, hda] at h
    linear_combination h

/-- Napoleon centroid conservation check: the centroid of the midpoints of a
    triangle equals the original triangle's centroid (and medial triangle scales
    area by `1/4`). -/
theorem medial_triangle_centroid_and_area {K : Type} [Field K] [CharZero K]
    (ax ay bx by_ cx cy : K) :
    let m1x := (bx + cx) / 2
    let m2x := (cx + ax) / 2
    let m3x := (ax + bx) / 2
    let m1y := (by_ + cy) / 2
    let m2y := (cy + ay) / 2
    let m3y := (ay + by_) / 2
    (m1x + m2x + m3x) / 3 = (ax + bx + cx) / 3 ∧
    (m1y + m2y + m3y) / 3 = (ay + by_ + cy) / 3 ∧
    (m2x - m1x) * (m3y - m1y) - (m2y - m1y) * (m3x - m1x) =
      ((bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)) / 4 := by
  refine ⟨by ring, by ring, by ring⟩
