import Mathlib.Tactic.Ring

namespace B02F_1

/-- If `r ∣ λ^2 + λ + 1`, then `r ∣ λ^3 - 1` and the conjugate eigenvalue `λ' = -λ - 1`
    also satisfies `r ∣ λ'^2 + λ' + 1`. -/
theorem glv_eigenvalue_cube_and_conj (r lam : ℤ) (h : r ∣ lam ^ 2 + lam + 1) :
    r ∣ lam ^ 3 - 1 ∧ r ∣ (-lam - 1) ^ 2 + (-lam - 1) + 1 := by
  rcases h with ⟨q, hq⟩
  constructor
  · refine ⟨(lam - 1) * q, ?_⟩
    calc
      lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
      _ = (lam - 1) * (r * q) := by rw [hq]
      _ = r * ((lam - 1) * q) := by ring
  · refine ⟨q, ?_⟩
    calc
      (-lam - 1) ^ 2 + (-lam - 1) + 1 = lam ^ 2 + lam + 1 := by ring
      _ = r * q := hq

/-- Exact 2D GLV scalar reconstruction congruence: for any short basis `(v11, v12)`, `(v21, v22)`
    of the kernel lattice `r ∣ v_i1 + v_i2 * λ` and any Babai integer rounding `(b1, b2)`,
    the decomposed scalars `k1 = k - b1*v11 - b2*v21`, `k2 = -b1*v12 - b2*v22` satisfy
    `r ∣ (k1 + k2 * λ) - k`. -/
theorem glv_kernel_reconstruction (r lam k v11 v12 v21 v22 b1 b2 : ℤ)
    (hv1 : r ∣ v11 + v12 * lam)
    (hv2 : r ∣ v21 + v22 * lam) :
    let k1 := k - b1 * v11 - b2 * v21
    let k2 := -b1 * v12 - b2 * v22
    r ∣ (k1 + k2 * lam) - k := by
  dsimp only
  rcases hv1 with ⟨q1, hq1⟩
  rcases hv2 with ⟨q2, hq2⟩
  refine ⟨-(b1 * q1 + b2 * q2), ?_⟩
  calc
    k - b1 * v11 - b2 * v21 + (-b1 * v12 - b2 * v22) * lam - k
        = -(b1 * (v11 + v12 * lam) + b2 * (v21 + v22 * lam)) := by ring
    _ = -(b1 * (r * q1) + b2 * (r * q2)) := by rw [hq1, hq2]
    _ = r * -(b1 * q1 + b2 * q2) := by ring

end B02F_1
