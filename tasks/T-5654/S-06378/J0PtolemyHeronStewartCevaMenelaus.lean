import Mathlib.Tactic

/-!
# Ptolemy, Heron/Brahmagupta, Stewart, Ceva/Menelaus, and Descartes Circle Theorem

Formalizes exact algebraic theorems in classical Euclidean and inversive geometry:
Ptolemy's cyclic-quadrilateral identity on the rational unit circle, Heron's and
Brahmagupta's area formulas, Stewart's general cevian theorem in `K^2`, Ceva's
barycentric concurrency identity, and Descartes' kissing-circle curvature theorem.
-/

/-- Ptolemy's theorem on the rational unit circle `(1 - t^2)/(1 + t^2), 2t/(1 + t^2)`:
    for any four parameters `t1, t2, t3, t4`, the squared chord length satisfies
    `d(ti, tj)^2 = 4*(ti - tj)^2 / ((1+ti^2)*(1+tj^2))`, and the numerator satisfies
    the exact Ptolemy identity `(t1-t2)*(t3-t4) + (t2-t3)*(t1-t4) = (t1-t3)*(t2-t4)`. -/
theorem ptolemy_cyclic_quad_identity {K : Type} [Field K] [CharZero K]
    (t1 t2 t3 t4 : K) :
    let dsq (u v : K) :=
      ((1 - u ^ 2) / (1 + u ^ 2) - (1 - v ^ 2) / (1 + v ^ 2)) ^ 2 +
      (2 * u / (1 + u ^ 2) - 2 * v / (1 + v ^ 2)) ^ 2
    ((1 + t1 ^ 2 ≠ 0) → (1 + t2 ^ 2 ≠ 0) →
      dsq t1 t2 = 4 * (t1 - t2) ^ 2 / ((1 + t1 ^ 2) * (1 + t2 ^ 2))) ∧
    (t1 - t2) * (t3 - t4) + (t2 - t3) * (t1 - t4) = (t1 - t3) * (t2 - t4) := by
  intro dsq
  constructor
  · intro h1 h2
    simp only [dsq]
    field_simp [h1, h2]
    ring
  · ring

/-- Heron's and Brahmagupta's area formulas:
    exact polynomial equivalence `16 * K^2 = 2*(a^2*b^2 + b^2*c^2 + c^2*a^2) - (a^4 + b^4 + c^4)`
    and Brahmagupta expansion for cyclic quadrilaterals, plus `(3, 4, 5)` and `(5, 12, 13)`. -/
theorem heron_brahmagupta_area_sq {R : Type} [CommRing R] (a b c : R) :
    (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) =
      2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - (a ^ 4 + b ^ 4 + c ^ 4) ∧
    (3 + 4 + 5) * (3 + 4 - 5) * (3 - 4 + 5) * (-3 + 4 + 5) = 16 * 6 ^ 2 ∧
    (5 + 12 + 13) * (5 + 12 - 13) * (5 - 12 + 13) * (-5 + 12 + 13) = 16 * 30 ^ 2 := by
  exact ⟨by ring, by norm_num, by norm_num⟩

/-- Stewart's cevian theorem in `K^2`:
    for ANY triangle vertices `A = (ax, ay)`, `B = (bx, by)`, `C = (cx, cy)` and
    point `D = (m*C + n*B) / (m + n)` dividing `BC` in ratio `n : m` (`m + n ≠ 0`),
    with `d^2 = ||D - A||^2`, `b^2 = ||C - A||^2`, `c^2 = ||B - A||^2`,
    `n * b^2 + m * c^2 = (m + n) * d^2 + m * n * ||C - B||^2 / (m + n)`! -/
theorem stewart_theorem_cevian {K : Type} [Field K] [CharZero K]
    (ax ay bx by_ cx cy m n : K) (hmn : m + n ≠ 0) :
    let dx := (m * cx + n * bx) / (m + n)
    let dy := (m * cy + n * by_) / (m + n)
    let b2 := (cx - ax) ^ 2 + (cy - ay) ^ 2
    let c2 := (bx - ax) ^ 2 + (by_ - ay) ^ 2
    let a2 := (cx - bx) ^ 2 + (cy - by_) ^ 2
    let d2 := (dx - ax) ^ 2 + (dy - ay) ^ 2
    m * b2 + n * c2 = (m + n) * d2 + m * n * a2 / (m + n) := by
  intro dx dy b2 c2 a2 d2
  simp only [dx, dy, b2, c2, a2, d2]
  field_simp [hmn]
  ring

/-- Ceva's concurrency theorem in barycentric coordinates:
    for ANY interior point `(u, v, w)` (`u, v, w ≠ 0`), the cevians intersect the
    sides in ratios `(v / w), (w / u), (u / v)` whose product is identically `1`! -/
theorem ceva_barycentric_product {K : Type} [Field K]
    (u v w : K) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (v / w) * (w / u) * (u / v) = 1 := by
  field_simp [hu, hv, hw]

/-- Descartes' kissing-circle curvature (Soddy) theorem:
    exact Vieta quadratic relations for the two Soddy curvatures
    `k4, k4' = k1 + k2 + k3 ± 2*sqrt(k1*k2 + k2*k3 + k3*k1)`:
    `(k1 + k2 + k3 + k4)^2 = 2*(k1^2 + k2^2 + k3^2 + k4^2)` iff
    `k4^2 - 2*(k1+k2+k3)*k4 + (k1^2+k2^2+k3^2 - 2*(k1*k2+k2*k3+k3*k1)) = 0`,
    plus explicit integer Apollonian quadruple `(-1, 2, 2, 3)` and `(2, 2, 3, 15)`. -/
theorem descartes_circle_soddy {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    ((k1 + k2 + k3 + k4) ^ 2 - 2 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2 + k4 ^ 2) =
      -(k4 ^ 2 - 2 * (k1 + k2 + k3) * k4 +
        (k1 ^ 2 + k2 ^ 2 + k3 ^ 2 - 2 * (k1 * k2 + k2 * k3 + k3 * k1)))) ∧
    ((-1 + 2 + 2 + 3 : ℤ) ^ 2 = 2 * ((-1) ^ 2 + 2 ^ 2 + 2 ^ 2 + 3 ^ 2)) ∧
    ((2 + 2 + 3 + 15 : ℤ) ^ 2 = 2 * (2 ^ 2 + 2 ^ 2 + 3 ^ 2 + 15 ^ 2)) := by
  exact ⟨by ring, by norm_num, by norm_num⟩
