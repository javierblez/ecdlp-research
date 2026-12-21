import Mathlib.Tactic

/-!
# Exact 2D Lagrange-Gauss Lattice Reduction and GLV Decomposition Bounds (D-06)

Original Lean 4 + Mathlib formalization of the exact integer vector geometry
underlying 2D Lagrange-Gauss lattice reduction used in GLV/GLS scalar
decomposition `k = k_1 + k_2 * λ (mod r)`:

1. `det2_shear_inv`: unimodular shear `(u, v) ↦ (u, v - q • u)` preserves `det2 u v`.
2. `det2_swap_neg`: swapping basis vectors negates `det2 u v` (so `|det2|` is invariant).
3. `lagrange_identity`: exact 2D identity
   `normSq u * normSq v = (dot u v)^2 + (det2 u v)^2`.
4. `lagrange_step_decreases`: whenever `|2 * (dot u v - q * normSq u)| ≤ normSq u` and
   `2 * |dot u v| > normSq u`, the shear strictly decreases `normSq v`.
5. `lagrange_hermite_bound`: for any reduced basis (`normSq u ≤ normSq v` and
   `2 * |dot u v| ≤ normSq u`), `3 * normSq u * normSq v ≤ 4 * (det2 u v)^2` and
   consequently `3 * (normSq u)^2 ≤ 4 * (det2 u v)^2` (Hermite constant `γ_2 = 2/√3`).
6. `babai_rounding_bound`: for any residual `r = α • u + β • v` over `ℝ` with
   `|α| ≤ 1/2` and `|β| ≤ 1/2` against a reduced basis, `normSq r ≤ (3/4) * normSq v`
   (sharp on the hexagonal lattice at `α = β = 1/2`).
-/

namespace LatticeLLL2D

/-- Squared Euclidean norm of a 2D vector. -/
def normSq {R : Type*} [Ring R] (u : R × R) : R :=
  u.1 ^ 2 + u.2 ^ 2

/-- Euclidean dot product of two 2D vectors. -/
def dot {R : Type*} [Ring R] (u v : R × R) : R :=
  u.1 * v.1 + u.2 * v.2

/-- Oriented 2×2 determinant of two 2D vectors. -/
def det2 {R : Type*} [Ring R] (u v : R × R) : R :=
  u.1 * v.2 - u.2 * v.1

/-- **1. Unimodular shear invariance of `det2`**. -/
theorem det2_shear_inv {R : Type*} [CommRing R] (u v : R × R) (q : R) :
    det2 u (v.1 - q * u.1, v.2 - q * u.2) = det2 u v := by
  unfold det2; ring

/-- **2. Basis swap negates `det2`**. -/
theorem det2_swap_neg {R : Type*} [CommRing R] (u v : R × R) :
    det2 v u = -det2 u v := by
  unfold det2; ring

/-- **3. Exact 2D Lagrange identity**: `‖u‖² ‖v‖² = ⟨u, v⟩² + det(u, v)²`. -/
theorem lagrange_identity {R : Type*} [CommRing R] (u v : R × R) :
    normSq u * normSq v = (dot u v) ^ 2 + (det2 u v) ^ 2 := by
  unfold normSq dot det2; ring

/-- **4. Exact Lagrange-Gauss reduction step strictly decreases `‖v‖²`**. -/
theorem lagrange_step_decreases (u v : ℤ × ℤ) (q : ℤ)
    (hred : 2 * |dot u v - q * normSq u| ≤ normSq u)
    (hbig : normSq u < 2 * |dot u v|) :
    normSq (v.1 - q * u.1, v.2 - q * u.2) < normSq v := by
  have hdiff : normSq v - normSq (v.1 - q * u.1, v.2 - q * u.2) =
      q * (2 * dot u v - q * normSq u) := by
    unfold normSq dot; ring
  have hsq : normSq u * (normSq v - normSq (v.1 - q * u.1, v.2 - q * u.2)) =
      (dot u v) ^ 2 - (dot u v - q * normSq u) ^ 2 := by
    rw [hdiff]; ring
  have hu_pos : 0 < normSq u := by
    by_contra h
    push_neg at h
    have h0 : normSq u = 0 := le_antisymm h (by unfold normSq; positivity)
    rw [h0] at hred
    have : dot u v - q * 0 = 0 := abs_nonpos_iff.mp (by linarith)
    simp at this
    rw [h0, this] at hbig
    simp at hbig
  have hlt : (dot u v - q * normSq u) ^ 2 < (dot u v) ^ 2 := by
    have h1 : (2 * (dot u v - q * normSq u)) ^ 2 ≤ (normSq u) ^ 2 := by
      nlinarith [sq_abs (dot u v - q * normSq u), abs_nonneg (dot u v - q * normSq u)]
    have h2 : (normSq u) ^ 2 < (2 * dot u v) ^ 2 := by
      nlinarith [sq_abs (dot u v), abs_nonneg (dot u v)]
    linarith
  nlinarith

/-- **5. Sharp 2D Hermite bound** for any Lagrange-Gauss reduced basis:
`3 ‖u‖² ‖v‖² ≤ 4 det(u,v)²` and `3 ‖u‖⁴ ≤ 4 det(u,v)²`. -/
theorem lagrange_hermite_bound (u v : ℤ × ℤ)
    (hle : normSq u ≤ normSq v)
    (hred : 2 * |dot u v| ≤ normSq u) :
    3 * normSq u * normSq v ≤ 4 * (det2 u v) ^ 2 ∧
      3 * (normSq u) ^ 2 ≤ 4 * (det2 u v) ^ 2 := by
  have hdot_sq : 4 * (dot u v) ^ 2 ≤ (normSq u) ^ 2 := by
    nlinarith [sq_abs (dot u v), abs_nonneg (dot u v)]
  have hlag := lagrange_identity u v
  have h1 : 4 * (dot u v) ^ 2 ≤ normSq u * normSq v := by
    have hu : 0 ≤ normSq u := by unfold normSq; positivity
    nlinarith
  have hmain : 3 * normSq u * normSq v ≤ 4 * (det2 u v) ^ 2 := by linarith
  have hu : 0 ≤ normSq u := by unfold normSq; positivity
  exact ⟨hmain, by nlinarith⟩

/-- **6. Babai rounding error bound** for GLV decomposition against a reduced basis:
if `|α| ≤ 1/2`, `|β| ≤ 1/2`, `‖u‖² ≤ ‖v‖²`, and `2 |⟨u, v⟩| ≤ ‖u‖²`, then
`‖α u + β v‖² ≤ (3/4) ‖v‖²` (sharp on the hexagonal lattice). -/
theorem babai_rounding_bound (u v : ℝ × ℝ) (α β : ℝ)
    (hα : |α| ≤ 1 / 2) (hβ : |β| ≤ 1 / 2)
    (hle : normSq u ≤ normSq v)
    (hred : 2 * |dot u v| ≤ normSq u) :
    normSq (α * u.1 + β * v.1, α * u.2 + β * v.2) ≤ (3 / 4) * normSq v := by
  have hexp : normSq (α * u.1 + β * v.1, α * u.2 + β * v.2) =
      α ^ 2 * normSq u + β ^ 2 * normSq v + 2 * (α * β * dot u v) := by
    unfold normSq dot; ring
  have hα2 : α ^ 2 ≤ 1 / 4 := by
    have := sq_abs α; nlinarith [abs_nonneg α]
  have hβ2 : β ^ 2 ≤ 1 / 4 := by
    have := sq_abs β; nlinarith [abs_nonneg β]
  have hαβ : |α * β| ≤ 1 / 4 := by
    rw [abs_mul]; nlinarith [abs_nonneg α, abs_nonneg β]
  have hcross : 2 * (α * β * dot u v) ≤ (1 / 4) * normSq u := by
    have h1 : α * β * dot u v ≤ |α * β| * |dot u v| := by
      calc α * β * dot u v ≤ |α * β * dot u v| := le_abs_self _
        _ = |α * β| * |dot u v| := abs_mul _ _
    have h2 : |α * β| * |dot u v| ≤ (1 / 4) * |dot u v| :=
      mul_le_mul_of_nonneg_right hαβ (abs_nonneg _)
    linarith
  have hu0 : 0 ≤ normSq u := by unfold normSq; positivity
  have hv0 : 0 ≤ normSq v := by unfold normSq; positivity
  rw [hexp]
  nlinarith

end LatticeLLL2D
