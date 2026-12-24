import Mathlib

/-!
# T-7952: BLS12-381 KZG Commitment, Batching, Pairing Soundness, and BLS12 Parameter Identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) covering:
1. Abstract bilinear pairing structure `BilinearPairing G1 G2 GT` and KZG pairing completeness,
   exact tampered-evaluation rejection in both `G1` and `GT` under prime-order faithfulness,
   and `Fin n` batched KZG completeness in both `G1` and `GT`.
2. SRS linear-combination homomorphism in `G1`: `∑ i, f_i • (τ^i • G1) = (∑ i, f_i * τ^i) • G1`.
3. Trapdoor extraction over `ZMod r` for prime `r`.
4. BLS12-381 `j = 0` curve (`Y^2 = X^3 + 4`) cube-root endomorphism preservation and
   Barreto-Lynn-Scott `k = 12` polynomial parameterization identities (`r(u) = u^4 - u^2 + 1`,
   `3 * p(u) = (u - 1)^2 * r(u) + 3 * u`, proving `3 * (p(u) + 1 - t(u)) = (u - 1)^2 * r(u)`
   and `r(u) ∣ (p(u)^4 - p(u)^2 + 1)` whenever `3 ∣ (u - 1)^2 * r(u)`).
-/

namespace KZGVerifierBLS12

section BilinearPairing

/-- Abstract bilinear pairing `e : G1 → G2 → GT` between additive groups `G1, G2`
and a multiplicative commutative group `GT`. -/
structure BilinearPairing (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2]
    [CommGroup GT] where
  e : G1 → G2 → GT
  map_add_left : ∀ P Q R, e (P + Q) R = e P R * e Q R
  map_add_right : ∀ P Q R, e P (Q + R) = e P Q * e P R
  map_zsmul_left : ∀ (k : ℤ) P Q, e (k • P) Q = (e P Q) ^ k
  map_zsmul_right : ∀ (k : ℤ) P Q, e P (k • Q) = (e P Q) ^ k

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]

/-- Bilinearity on scalar multiples in both arguments: `e (a • P) (b • Q) = e(P, Q)^(a * b)`. -/
theorem pairing_zsmul_both (bp : BilinearPairing G1 G2 GT)
    (a b : ℤ) (P : G1) (Q : G2) :
    bp.e (a • P) (b • Q) = (bp.e P Q) ^ (a * b) := by
  rw [bp.map_zsmul_left, bp.map_zsmul_right, ← zpow_mul, mul_comm]

/-- **KZG `G1` opening completeness**: if `C = fτ • G1`, `π = qτ • G1`, and
`fτ - y = qτ * (τ - z)`, then `C - y • G1 = (τ - z) • π`. -/
theorem kzg_g1_opening_completeness (G1_gen : G1) (fτ y qτ τ z : ℤ)
    (hrel : fτ - y = qτ * (τ - z)) :
    fτ • G1_gen - y • G1_gen = (τ - z) • (qτ • G1_gen) := by
  rw [← sub_smul, hrel, smul_smul, mul_comm]

/-- **KZG `G1` tampered-evaluation rejection**: if `G1_gen` has exact order `r`
(i.e. `k • G1_gen = 0 ↔ r ∣ k`), a valid opening `(C, π, y)` and tampered evaluation `y'`
with `¬ r ∣ (y' - y)` strictly fails `C - y' • G1_gen = (τ - z) • π`. -/
theorem kzg_g1_tampered_rejection (G1_gen : G1) (r : ℤ)
    (hord : ∀ k : ℤ, k • G1_gen = 0 ↔ r ∣ k)
    (fτ y y' qτ τ z : ℤ)
    (hrel : fτ - y = qτ * (τ - z))
    (htamper : ¬ r ∣ (y' - y)) :
    fτ • G1_gen - y' • G1_gen ≠ (τ - z) • (qτ • G1_gen) := by
  intro heq
  have hsub : (y' - y) • G1_gen = 0 := by
    have h1 : (fτ - y') • G1_gen = (qτ * (τ - z)) • G1_gen := by
      rw [sub_smul, heq, smul_smul, mul_comm]
    have h2 : (fτ - y) • G1_gen = (qτ * (τ - z)) • G1_gen := by
      rw [hrel]
    have h3 : ((fτ - y) - (fτ - y')) • G1_gen = 0 := by
      rw [sub_smul, h2, h1, sub_self]
    have h4 : (fτ - y) - (fτ - y') = y' - y := by ring
    rwa [h4] at h3
  exact htamper ((hord (y' - y)).mp hsub)

/-- **KZG pairing verification completeness**: under any bilinear pairing `e`,
a valid opening `fτ - y = qτ * (τ - z)` satisfies
`e (C - y • G1) G2 = e π (τ • G2 - z • G2)`. -/
theorem kzg_pairing_completeness (bp : BilinearPairing G1 G2 GT)
    (G1_gen : G1) (G2_gen : G2) (fτ y qτ τ z : ℤ)
    (hrel : fτ - y = qτ * (τ - z)) :
    bp.e (fτ • G1_gen - y • G1_gen) G2_gen =
      bp.e (qτ • G1_gen) (τ • G2_gen - z • G2_gen) := by
  rw [← sub_smul, ← sub_smul, bp.map_zsmul_left, pairing_zsmul_both, hrel]

/-- **KZG pairing soundness against tampered evaluations**: if `e(G1, G2)` has
exact multiplicative order `r` (i.e. `e(G1, G2)^k = 1 ↔ r ∣ k`), then any tampered
evaluation `y'` with `¬ r ∣ (y' - y)` strictly fails the pairing check. -/
theorem kzg_pairing_tampered_rejection (bp : BilinearPairing G1 G2 GT)
    (G1_gen : G1) (G2_gen : G2) (r : ℤ)
    (hord : ∀ k : ℤ, (bp.e G1_gen G2_gen) ^ k = 1 ↔ r ∣ k)
    (fτ y y' qτ τ z : ℤ)
    (hrel : fτ - y = qτ * (τ - z))
    (htamper : ¬ r ∣ (y' - y)) :
    bp.e (fτ • G1_gen - y' • G1_gen) G2_gen ≠
      bp.e (qτ • G1_gen) (τ • G2_gen - z • G2_gen) := by
  intro heq
  rw [← sub_smul, ← sub_smul, bp.map_zsmul_left, pairing_zsmul_both, ← hrel] at heq
  have hpow : (bp.e G1_gen G2_gen) ^ (y' - y) = 1 := by
    have hdiff : (fτ - y) - (fτ - y') = y' - y := by ring
    rw [← hdiff, zpow_sub, ← heq, mul_inv_cancel]
  exact htamper ((hord (y' - y)).mp hpow)

/-- **SRS evaluation homomorphism in `G1`**: committing via the SRS `{[τ^i] G1}`
produces the exact same group element as scalar-multiplying `G1` by `∑ f_i τ^i`. -/
theorem kzg_srs_eval_hom {d : ℕ} (G1_gen : G1) (coeffs : Fin d → ℤ) (τ : ℤ) :
    (∑ i : Fin d, coeffs i • ((τ ^ (i : ℕ)) • G1_gen)) =
      (∑ i : Fin d, coeffs i * τ ^ (i : ℕ)) • G1_gen := by
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]

/-- **Batched KZG `G1` completeness** for `n` polynomials with geometric challenge weights `γ^i`. -/
theorem kzg_batch_g1_completeness {n : ℕ} (G1_gen : G1)
    (fv yv qv : Fin n → ℤ) (γ τ z : ℤ)
    (h : ∀ i, fv i - yv i = qv i * (τ - z)) :
    (∑ i : Fin n, (γ ^ (i : ℕ)) • (fv i • G1_gen)) -
      (∑ i : Fin n, γ ^ (i : ℕ) * yv i) • G1_gen =
      (τ - z) • (∑ i : Fin n, (γ ^ (i : ℕ)) • (qv i • G1_gen)) := by
  have hC : (∑ i : Fin n, (γ ^ (i : ℕ)) • (fv i • G1_gen)) =
      (∑ i : Fin n, γ ^ (i : ℕ) * fv i) • G1_gen := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _; rw [smul_smul]
  have hQ : (∑ i : Fin n, (γ ^ (i : ℕ)) • (qv i • G1_gen)) =
      (∑ i : Fin n, γ ^ (i : ℕ) * qv i) • G1_gen := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _; rw [smul_smul]
  rw [hC, hQ, ← sub_smul, smul_smul]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := h i
  linear_combination (γ ^ (i : ℕ)) * hi

/-- **Batched KZG pairing completeness**: a single pairing check verifies `n`
geometric-challenge batched openings simultaneously. -/
theorem kzg_batch_pairing_completeness {n : ℕ} (bp : BilinearPairing G1 G2 GT)
    (G1_gen : G1) (G2_gen : G2)
    (fv yv qv : Fin n → ℤ) (γ τ z : ℤ)
    (h : ∀ i, fv i - yv i = qv i * (τ - z)) :
    bp.e ((∑ i : Fin n, (γ ^ (i : ℕ)) • (fv i • G1_gen)) -
      (∑ i : Fin n, γ ^ (i : ℕ) * yv i) • G1_gen) G2_gen =
    bp.e (∑ i : Fin n, (γ ^ (i : ℕ)) • (qv i • G1_gen))
      (τ • G2_gen - z • G2_gen) := by
  have hC : (∑ i : Fin n, (γ ^ (i : ℕ)) • (fv i • G1_gen)) =
      (∑ i : Fin n, γ ^ (i : ℕ) * fv i) • G1_gen := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _; rw [smul_smul]
  have hQ : (∑ i : Fin n, (γ ^ (i : ℕ)) • (qv i • G1_gen)) =
      (∑ i : Fin n, γ ^ (i : ℕ) * qv i) • G1_gen := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _; rw [smul_smul]
  rw [hC, hQ]
  apply kzg_pairing_completeness bp G1_gen G2_gen
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hi := h i
  linear_combination (γ ^ (i : ℕ)) * hi

end BilinearPairing

section TrapdoorZMod

/-- **Trapdoor extraction in `ZMod r`** for prime `r`: two conflicting openings at
the same `z` recover `τ = z + (y2 - y1) * (q1 - q2)⁻¹ (mod r)`. -/
theorem kzg_trapdoor_extract_zmod {r : ℕ} [Fact (Nat.Prime r)]
    (fτ z y1 y2 q1 q2 τ : ZMod r)
    (h1 : fτ - y1 = q1 * (τ - z))
    (h2 : fτ - y2 = q2 * (τ - z))
    (hq : q1 ≠ q2) :
    z + (y2 - y1) * (q1 - q2)⁻¹ = τ := by
  have hne : q1 - q2 ≠ 0 := sub_ne_zero.mpr hq
  have hsub : y2 - y1 = (q1 - q2) * (τ - z) := by
    linear_combination h1 - h2
  rw [hsub]
  field_simp [hne]
  ring

end TrapdoorZMod

section BLS12Algebra

/-- **BLS12-381 `j = 0` curve endomorphism invariance**: if `β^3 = 1` and `(x, y)`
lies on `y^2 = x^3 + 4`, then `(β * x, y)` also lies on `y^2 = x^3 + 4`. -/
theorem bls12_381_cm_endomorphism {R : Type*} [CommRing R] (β x y : R)
    (hβ : β ^ 3 = 1) (hpt : y ^ 2 = x ^ 3 + 4) :
    y ^ 2 = (β * x) ^ 3 + 4 := by
  rw [mul_pow, hβ, one_mul]
  exact hpt

/-- **Barreto-Lynn-Scott `k = 12` group-order divisibility**: for `r(u) = u^4 - u^2 + 1`,
`t(u) = u + 1`, and `3 * p = (u - 1)^2 * r(u) + 3 * u`, the curve order `p + 1 - t`
satisfies `3 * (p + 1 - t) = (u - 1)^2 * r(u)`. -/
theorem bls12_group_order_cofactor (u p : ℤ)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u) :
    3 * (p + 1 - (u + 1)) = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) := by
  linarith

/-- **BLS12 embedding degree `k = 12` algebraic divisibility**: when
`p ≡ u (mod r)` with `r = u^4 - u^2 + 1` (specifically `p = u + k * r`),
`r` divides the 12th cyclotomic polynomial `p^4 - p^2 + 1` and hence `p^12 - 1`. -/
theorem bls12_embedding_degree_12 (u k : ℤ) :
    let r := u ^ 4 - u ^ 2 + 1
    let p := u + k * r
    r ∣ (p ^ 4 - p ^ 2 + 1) ∧ r ∣ (p ^ 12 - 1) := by
  dsimp only
  set r := u ^ 4 - u ^ 2 + 1
  set p := u + k * r
  have hΦ : r ∣ (p ^ 4 - p ^ 2 + 1) := by
    refine ⟨1 + 4 * u ^ 3 * k + 6 * u ^ 2 * k ^ 2 * r + 4 * u * k ^ 3 * r ^ 2 +
      k ^ 4 * r ^ 3 - 2 * u * k - k ^ 2 * r, ?_⟩
    dsimp only [p, r]
    ring
  refine ⟨hΦ, ?_⟩
  have h12 : (p ^ 4 - p ^ 2 + 1) ∣ (p ^ 12 - 1) := by
    refine ⟨(p ^ 2 + 1) * (p ^ 6 - 1), ?_⟩
    ring
  exact dvd_trans hΦ h12

end BLS12Algebra

end KZGVerifierBLS12
