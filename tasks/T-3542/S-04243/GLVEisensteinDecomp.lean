import Mathlib.Tactic

/-!
# GLV Eisenstein-Lattice Endomorphism Algebra and Cramer Scalar Decomposition (D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic identities for
the `j = 0` GLV endomorphism `φ(P) = λ • P` (`λ^2 + λ + 1 ≡ 0 (mod r)`) and
its 2D short-vector lattice decomposition (`T-0104`):

1. `glv_eis_cube_one`: if `r ∣ λ^2 + λ + 1`, then `r ∣ λ^3 - 1` and
   `r ∣ (-λ)^6 - 1`, matching the exact 6-element automorphism group `G_6`.
2. `glv_eis_twin_root`: if `r ∣ λ^2 + λ + 1`, then `μ = -(λ + 1)` is the twin
   root satisfying `r ∣ μ^2 + μ + 1`, `r ∣ λ + μ + 1`, and `r ∣ λ * μ - 1`.
3. `glv_eis_endo_action`: for any `φ : G →+ G` with `φ (φ P) + φ P + P = 0`,
   `φ (φ (φ P)) = P` and `(-φ)^[6] P = P` (exact `G_6` orbit periodicity).
4. `glv_eis_cramer_decomp`: given two basis vectors `(a1, b1), (a2, b2) : ℤ × ℤ`
   in the GLV kernel lattice (`r ∣ a_i + b_i * λ`) and integers `c1, c2 : ℤ`,
   setting `k1 = k - c1 * a1 - c2 * a2`, `k2 = -(c1 * b1 + c2 * b2)` yields
   `r ∣ k - (k1 + k2 * λ)` identically (exact lattice-coset preservation!).
5. `glv_eis_group_recovery`: under `φ P = λ • P` and `r • P = 0`, the Cramer-reduced
   pair satisfies `k • P = k1 • P + k2 • φ P` exactly.
6. `glv_eis_norm_min_ratio`: for the Eisenstein short vector `(a, b)` with
   `a^2 - a*b + b^2 = r`, both `a^2 ≤ (4/3)*r` and `b^2 ≤ (4/3)*r` (sharp
   `√(4r/3)` coordinate bound for `j = 0` GLV!).
-/

namespace GLVEisensteinDecomp

/-- **1. Cube and sixth-root divisibility** from `r ∣ λ^2 + λ + 1`. -/
theorem glv_eis_cube_one {R : Type*} [CommRing R] {r lam : R}
    (h : r ∣ lam ^ 2 + lam + 1) :
    r ∣ lam ^ 3 - 1 ∧ r ∣ (-lam) ^ 6 - 1 := by
  constructor
  · exact dvd_trans h ⟨lam - 1, by ring⟩
  · exact dvd_trans h ⟨(lam - 1) * (lam ^ 3 + 1), by ring⟩

/-- **2. Twin primitive cube root `μ = -(λ + 1)`** satisfies Vieta relations mod `r`. -/
theorem glv_eis_twin_root {R : Type*} [CommRing R] {r lam : R}
    (h : r ∣ lam ^ 2 + lam + 1) :
    let mu := -(lam + 1)
    r ∣ mu ^ 2 + mu + 1 ∧ lam + mu + 1 = 0 ∧ r ∣ lam * mu - 1 := by
  dsimp only
  refine ⟨?_, by ring, ?_⟩
  · exact dvd_trans h ⟨1, by ring⟩
  · exact dvd_trans h ⟨-1, by ring⟩

/-- **3. Endomorphism `φ^2 + φ + 1 = 0` implies `φ^3 = id` and `(-φ)^6 = id`**. -/
theorem glv_eis_endo_action {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hmin : ∀ P : G, φ (φ P) + φ P + P = 0) (P : G) :
    φ (φ (φ P)) = P ∧ (fun x => -φ x)^[6] P = P := by
  have h3 : ∀ x : G, φ (φ (φ x)) = x := by
    intro x
    have h1 := hmin x
    have h2 := hmin (φ x)
    have hdiff : φ (φ (φ x)) - x = 0 := by
      calc φ (φ (φ x)) - x
          = (φ (φ (φ x)) + φ (φ x) + φ x) - (φ (φ x) + φ x + x) := by abel
        _ = 0 - 0 := by rw [h2, h1]
        _ = 0 := sub_zero 0
    exact sub_eq_zero.mp hdiff
  refine ⟨h3 P, ?_⟩
  change -φ (-φ (-φ (-φ (-φ (-φ P))))) = P
  simp only [map_neg, neg_neg]
  rw [h3 P, h3 P]

/-- **4. Exact GLV kernel-lattice coset preservation** for Cramer decomposition. -/
theorem glv_eis_cramer_decomp {r lam a1 b1 a2 b2 k c1 c2 : ℤ}
    (hv1 : r ∣ a1 + b1 * lam) (hv2 : r ∣ a2 + b2 * lam) :
    let k1 := k - c1 * a1 - c2 * a2
    let k2 := -(c1 * b1 + c2 * b2)
    r ∣ k - (k1 + k2 * lam) := by
  dsimp only
  have hid : k - (k - c1 * a1 - c2 * a2 + -(c1 * b1 + c2 * b2) * lam) =
      c1 * (a1 + b1 * lam) + c2 * (a2 + b2 * lam) := by ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right hv1 c1) (dvd_mul_of_dvd_right hv2 c2)

/-- **5. Exact group scalar recovery `k • P = k1 • P + k2 • φ P`**. -/
theorem glv_eis_group_recovery {G : Type*} [AddCommGroup G]
    (φ : G →+ G) {P : G} {r lam k k1 k2 : ℤ}
    (hord : r • P = 0) (hlam : φ P = lam • P)
    (hmod : r ∣ k - (k1 + k2 * lam)) :
    k • P = k1 • P + k2 • φ P := by
  rcases hmod with ⟨q, hq⟩
  have hk : k = k1 + k2 * lam + q * r := by linarith
  calc k • P = (k1 + k2 * lam + q * r) • P := by rw [hk]
    _ = k1 • P + k2 • (lam • P) + q • (r • P) := by rw [add_smul, add_smul, mul_smul, mul_smul]
    _ = k1 • P + k2 • (lam • P) + 0 := by rw [hord, smul_zero]
    _ = k1 • P + k2 • φ P := by rw [add_zero, ← hlam]

/-- **6. Sharp Eisenstein coordinate bound**: `a^2 - a*b + b^2 = r ⇒ 3*a^2 ≤ 4*r ∧ 3*b^2 ≤ 4*r`. -/
theorem glv_eis_norm_min_ratio {a b r : ℤ} (h : a ^ 2 - a * b + b ^ 2 = r) :
    3 * a ^ 2 ≤ 4 * r ∧ 3 * b ^ 2 ≤ 4 * r := by
  constructor
  · nlinarith [sq_nonneg (a - 2 * b)]
  · nlinarith [sq_nonneg (2 * a - b)]

end GLVEisensteinDecomp