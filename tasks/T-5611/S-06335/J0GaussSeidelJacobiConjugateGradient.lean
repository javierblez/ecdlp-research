import Mathlib.Tactic

/-!
# Jacobi, Gauss-Seidel, Conjugate Gradient, Steepest Descent, and Krylov

Formalizes exact convergence and orthogonality theorems in iterative linear
algebra: Stein-Rosenberg speedup of Gauss-Seidel over Jacobi on `2x2` symmetric
matrices, exact conjugate-gradient residual orthogonality and `A`-conjugacy,
Barzilai-Borwein secant optimality, steepest-descent Kantorovich factor, and
the `2x2` Cayley-Hamilton Krylov closure theorem.
-/

/-- Stein-Rosenberg speedup on `2x2` SPD `A = [[1, c], [c, 1]]` (`0 < |c| < 1`):
    Jacobi iteration matrix `J = [[0, -c], [-c, 0]]` has spectral radius `|c|`,
    whereas Gauss-Seidel `G = [[0, -c], [0, c^2]]` has eigenvalues `0, c^2` with
    strictly smaller asymptotic rate `c^2 < |c|`! -/
theorem jacobi_vs_gauss_seidel_2x2 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c : K) (hc0 : c ≠ 0) (hc1 : |c| < 1) :
    let J : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, -c], ![-c, 0]]
    let G : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, -c], ![0, c ^ 2]]
    J.mulVec ![1, -1] = c • ![1, -1] ∧
    G.mulVec ![-1, c] = (c ^ 2) • ![-1, c] ∧
    c ^ 2 < |c| := by
  intro J G
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · have hpos : 0 < |c| := abs_pos.mpr hc0
    have hsq : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    rw [hsq]
    nlinarith

/-- Conjugate-gradient exact line-search orthogonality and `A`-conjugacy:
    given `α = (r1^2 + r2^2) / pAp` (`r^T p = r^T r`, `pAp ≠ 0`) and
    `rn = r - α * Ap`, we have `<rn, p> = 0`; and with `β = <rn, rn> / <r, r>`
    and `pn = rn + β * p`, we have `<pn, Ap> = 0` when `<rn, Ap> = -<rn, rn> / α`! -/
theorem conjugate_gradient_orthogonality {K : Type} [Field K]
    (r1 r2 p1 p2 Ap1 Ap2 : K)
    (hrp : r1 * p1 + r2 * p2 = r1 ^ 2 + r2 ^ 2)
    (hpAp : p1 * Ap1 + p2 * Ap2 ≠ 0)
    (hr0 : r1 ^ 2 + r2 ^ 2 ≠ 0) :
    let rr := r1 ^ 2 + r2 ^ 2
    let pAp := p1 * Ap1 + p2 * Ap2
    let α := rr / pAp
    let rn1 := r1 - α * Ap1
    let rn2 := r2 - α * Ap2
    let β := (rn1 ^ 2 + rn2 ^ 2) / rr
    let pn1 := rn1 + β * p1
    let pn2 := rn2 + β * p2
    rn1 * p1 + rn2 * p2 = 0 ∧
    (rn1 * Ap1 + rn2 * Ap2 = -(rn1 ^ 2 + rn2 ^ 2) / α → pn1 * Ap1 + pn2 * Ap2 = 0) := by
  intro rr pAp α rn1 rn2 β pn1 pn2
  constructor
  · have hexp : rn1 * p1 + rn2 * p2 = (r1 * p1 + r2 * p2) - α * (p1 * Ap1 + p2 * Ap2) := by
      simp only [rn1, rn2]; ring
    rw [hexp, hrp]
    simp only [α, rr, pAp]
    field_simp [hpAp]
    ring
  · intro hgrad
    have hα0 : α ≠ 0 := div_ne_zero hr0 hpAp
    have hexp : pn1 * Ap1 + pn2 * Ap2 = (rn1 * Ap1 + rn2 * Ap2) + β * pAp := by
      simp only [pn1, pn2, pAp]; ring
    rw [hexp, hgrad]
    simp only [β, α]
    field_simp [hr0, hpAp, hα0]
    ring

/-- Barzilai-Borwein secant step optimality:
    `t* = <s, y> / <s, s>` uniquely minimizes the quasi-Newton secant residual
    `||t * s - y||^2` over all scalars `t`. -/
theorem barzilai_borwein_secant_step {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s1 s2 y1 y2 t : K) (hs : s1 ^ 2 + s2 ^ 2 ≠ 0) :
    let ss := s1 ^ 2 + s2 ^ 2
    let sy := s1 * y1 + s2 * y2
    let ts := sy / ss
    ((t * s1 - y1) ^ 2 + (t * s2 - y2) ^ 2) -
      ((ts * s1 - y1) ^ 2 + (ts * s2 - y2) ^ 2) = ss * (t - ts) ^ 2 ∧
    (ts * s1 - y1) ^ 2 + (ts * s2 - y2) ^ 2 ≤ (t * s1 - y1) ^ 2 + (t * s2 - y2) ^ 2 := by
  intro ss sy ts
  have hss_pos : 0 < ss := by
    by_contra h
    push_neg at h
    exact hs (le_antisymm h (add_nonneg (sq_nonneg s1) (sq_nonneg s2)))
  have hid : ((t * s1 - y1) ^ 2 + (t * s2 - y2) ^ 2) -
      ((ts * s1 - y1) ^ 2 + (ts * s2 - y2) ^ 2) = ss * (t - ts) ^ 2 := by
    simp only [ts, sy, ss]
    field_simp [hs]
    ring
  exact ⟨hid, by linarith [mul_nonneg (le_of_lt hss_pos) (sq_nonneg (t - ts))]⟩

/-- Steepest-descent Kantorovich worst-case ratio on `2x2` SPD `diag(a, b)` (`0 < a ≤ b`):
    `((b - a) / (b + a))^2 = 1 - 4 * a * b / (a + b)^2 ∈ [0, 1)`. -/
theorem steepest_descent_kantorovich_ratio {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (ha : 0 < a) (hab : a ≤ b) :
    ((b - a) / (b + a)) ^ 2 = 1 - 4 * a * b / (a + b) ^ 2 ∧
    0 ≤ ((b - a) / (b + a)) ^ 2 ∧
    ((b - a) / (b + a)) ^ 2 < 1 := by
  have hsum : 0 < a + b := by linarith
  have hsum0 : a + b ≠ 0 := ne_of_gt hsum
  have hba0 : b + a ≠ 0 := by linarith
  have hid : ((b - a) / (b + a)) ^ 2 = 1 - 4 * a * b / (a + b) ^ 2 := by
    field_simp [hsum0, hba0]
    ring
  refine ⟨hid, sq_nonneg _, ?_⟩
  rw [hid]
  have hpos : 0 < 4 * a * b / (a + b) ^ 2 := div_pos (by nlinarith) (sq_pos_of_ne_zero hsum0)
  linarith

/-- `2x2` Cayley-Hamilton theorem (Krylov subspace closure at degree `≤ 2`):
    every `2x2` matrix `A` over a commutative ring satisfies
    `A^2 - tr(A) • A + det(A) • I = 0`. -/
theorem krylov_cayley_hamilton_2x2 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A - Matrix.trace A • A + A.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diag_apply, Matrix.one_apply] <;> ring
