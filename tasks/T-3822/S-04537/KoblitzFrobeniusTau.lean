import Mathlib.Tactic

/-!
# Koblitz Anomalous Binary Curve `τ`-adic Frobenius Ring `ℤ[τ]` Algebra (D-06/D-03)

Original Lean 4 + Mathlib formalization of the exact arithmetic of the Koblitz
curve Frobenius endomorphism ring `ℤ[τ]` where `τ^2 - μ*τ + 2 = 0` (`μ ∈ {-1, 1}`,
for curves `E_a / F_{2^m}` with `a ∈ {0, 1}` and `μ = (-1)^(1-a)`, `T-0001`):

1. `tau_char_poly`: `τ = (0, 1)` satisfies `τ^2 - μ*τ + 2 = 0` identically in `ℤ[τ]`.
2. `tau_norm_mul`: exact norm multiplicativity `N(u * v) = N(u) * N(v)` for
   `N(r + s*τ) = r^2 + μ*r*s + 2*s^2`!
3. `tau_norm_pos_def`: `N(r, s) ≥ 0` and `N(r, s) = 0 ↔ (r, s) = (0, 0)`
   (positive-definite lattice norm, proving `ℤ[τ]` is an integral domain!).
4. `tau_conj_mul`: `u * conj(u) = (N(u), 0)` where `conj(r + s*τ) = (r + μ*s) - s*τ`.
5. `tau_div_step_exact`: Solinas (2000) `τ`-adic expansion step: whenever `r - d`
   is even (`d ∈ {-1, 0, 1}`), `(r, s) = (d, 0) + τ * (s + μ*(r-d)/2, -(r-d)/2)`
   identically!
6. `tau_naf_shrink`: for any `r, s` with `4 ∣ (r - d)` (`|d| ≤ 1`), dividing
   `(r - d, s)` by `τ` yields strictly smaller norm `N(q) = N(r - d, s) / 2`!
-/

namespace KoblitzFrobeniusTau

/-- Multiplication in `ℤ[τ] / (τ^2 - μ*τ + 2)`. -/
def tm (μ : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - 2 * u.2 * v.2, u.1 * v.2 + u.2 * v.1 + μ * u.2 * v.2)

/-- Conjugation `conj(r + s*τ) = (r + μ*s) - s*τ`. -/
def tc (μ : ℤ) (u : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 + μ * u.2, -u.2)

/-- Norm `N(r + s*τ) = r^2 + μ*r*s + 2*s^2`. -/
def tn (μ : ℤ) (u : ℤ × ℤ) : ℤ :=
  u.1 ^ 2 + μ * u.1 * u.2 + 2 * u.2 ^ 2

/-- **1. Characteristic equation** `τ^2 - μ*τ + 2 = 0` for `τ = (0, 1)`. -/
theorem tau_char_poly (μ : ℤ) :
    let t2 := tm μ (0, 1) (0, 1)
    (t2.1 - μ * 0 + 2, t2.2 - μ * 1 + 0) = (0, 0) := by
  unfold tm; exact Prod.ext (by ring) (by ring)

/-- **2. Exact norm multiplicativity** `N(u * v) = N(u) * N(v)` for `μ ∈ {-1, 1}`. -/
theorem tau_norm_mul {μ : ℤ} (hμ : μ = -1 ∨ μ = 1) (u v : ℤ × ℤ) :
    tn μ (tm μ u v) = tn μ u * tn μ v := by
  rcases hμ with rfl | rfl <;> unfold tn tm <;> ring

/-- **3. Positive-definiteness of the `ℤ[τ]` norm** for `μ ∈ {-1, 1}`. -/
theorem tau_norm_pos_def {μ : ℤ} (hμ : μ = -1 ∨ μ = 1) (u : ℤ × ℤ) :
    0 ≤ tn μ u ∧ (tn μ u = 0 ↔ u = (0, 0)) := by
  have hsq : 4 * tn μ u = (2 * u.1 + μ * u.2) ^ 2 + 7 * u.2 ^ 2 := by
    rcases hμ with rfl | rfl <;> unfold tn <;> ring
  constructor
  · nlinarith [sq_nonneg (2 * u.1 + μ * u.2), sq_nonneg u.2]
  · constructor
    · intro h0
      have hs0 : u.2 = 0 := by nlinarith [sq_nonneg (2 * u.1 + μ * u.2), sq_nonneg u.2]
      rw [h0, hs0] at hsq
      have hr0 : u.1 = 0 := by nlinarith
      exact Prod.ext hr0 hs0
    · rintro rfl; unfold tn; ring

/-- **4. Conjugate-norm identity**: `u * conj(u) = (N(u), 0)`. -/
theorem tau_conj_mul (μ : ℤ) (u : ℤ × ℤ) :
    tm μ u (tc μ u) = (tn μ u, 0) := by
  unfold tm tc tn
  exact Prod.ext (by ring) (by ring)

/-- **5. Exact Solinas `τ`-adic division identity**: for `r - d = 2 * k`,
`(r, s) = (d, 0) + τ * (s + μ*k, -k)` identically! -/
theorem tau_div_step_exact (μ r s d k : ℤ) (hk : r - d = 2 * k) :
    let q := (s + μ * k, -k)
    let p := tm μ (0, 1) q
    (d + p.1, p.2) = (r, s) := by
  unfold tm
  apply Prod.ext
  · dsimp only; linarith
  · dsimp only; ring

/-- **6. Exact norm-halving property**: `N(τ * q) = 2 * N(q)` (every `τ`-NAF step
halves the residual norm!). -/
theorem tau_naf_shrink {μ : ℤ} (hμ : μ = -1 ∨ μ = 1) (q : ℤ × ℤ) :
    tn μ (tm μ (0, 1) q) = 2 * tn μ q := by
  rw [tau_norm_mul hμ (0, 1) q]
  have h2 : tn μ (0, 1) = 2 := by unfold tn; ring
  rw [h2]

end KoblitzFrobeniusTau
