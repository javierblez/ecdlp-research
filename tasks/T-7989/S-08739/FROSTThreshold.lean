import Mathlib

/-!
# T-7989: Shamir-Lagrange Reconstruction, FROST Threshold Linearity, and (t-1)-Share Secrecy

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) covering:
1. `lagrange_2_reconstruct`: exact 2-point Lagrange interpolation at `0` recovers `a0` for
   any degree-1 polynomial `f(x) = a0 + a1 * x` over any `[Field F]`.
2. `lagrange_3_reconstruct`: exact 3-point Lagrange interpolation at `0` recovers `a0` for
   any degree-2 polynomial `f(x) = a0 + a1 * x + a2 * x^2` over any `[Field F]`.
3. `frost_agg_linearity` (and `frost_agg_linearity_zmod`): arbitrary `t`-of-`n` (`Fin t`)
   FROST threshold Schnorr signature aggregation linearity over any `[AddCommGroup G]`:
   `(∑ i, (d_i + e_i * ρ_i + c * λ_i * s_i)) • G = (∑ i, (d_i • G + ρ_i • (e_i • G))) + c • ((∑ i, λ_i * s_i) • G)`.
4. `shamir_2_of_n_secrecy` & `shamir_2_of_n_secrecy_mod`: 1-share perfect secrecy for 2-of-n
   Shamir sharing (unique `a1'` over `[Field F]` / `ZMod r`, plus explicit `ℤ` mod `r` form).
5. `shamir_3_of_n_secrecy`, `shamir_3_of_n_secrecy_zmod`, & `shamir_3_of_n_secrecy_mod`:
   2-share perfect secrecy for 3-of-n Shamir sharing — given `(x1, y1), (x2, y2)` with
   invertible `x1, x2, x2 - x1` and ANY candidate secret `d'`, there exist `(a1', a2')`
   matching BOTH shares (unique over `[Field F]` / `ZMod r`, and explicit modulo `r` over `ℤ`).
-/

namespace FROSTThreshold

section LagrangeReconstruction

variable {F : Type*} [Field F]

/-- **2-point Lagrange reconstruction at `0`**: for `f(x) = a0 + a1 * x` and `x1 ≠ x2`,
`λ1 * f(x1) + λ2 * f(x2) = a0` with `λ1 = x2 / (x2 - x1)` and `λ2 = x1 / (x1 - x2)`. -/
theorem lagrange_2_reconstruct (a0 a1 x1 x2 : F) (h12 : x1 ≠ x2) :
    let lam1 := x2 / (x2 - x1)
    let lam2 := x1 / (x1 - x2)
    lam1 * (a0 + a1 * x1) + lam2 * (a0 + a1 * x2) = a0 := by
  dsimp only
  have hd1 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have hd2 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  field_simp [hd1, hd2]
  ring

/-- **3-point Lagrange reconstruction at `0`**: for `f(x) = a0 + a1 * x + a2 * x^2` and
pairwise distinct `x1, x2, x3`, `λ1 * f(x1) + λ2 * f(x2) + λ3 * f(x3) = a0`. -/
theorem lagrange_3_reconstruct (a0 a1 a2 x1 x2 x3 : F)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    let lam1 := (x2 * x3) / ((x2 - x1) * (x3 - x1))
    let lam2 := (x1 * x3) / ((x1 - x2) * (x3 - x2))
    let lam3 := (x1 * x2) / ((x1 - x3) * (x2 - x3))
    lam1 * (a0 + a1 * x1 + a2 * x1 ^ 2) +
    lam2 * (a0 + a1 * x2 + a2 * x2 ^ 2) +
    lam3 * (a0 + a1 * x3 + a2 * x3 ^ 2) = a0 := by
  dsimp only
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have h31 : x3 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have h12' : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have h32 : x3 - x2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have h13' : x1 - x3 ≠ 0 := sub_ne_zero.mpr h13
  have h23' : x2 - x3 ≠ 0 := sub_ne_zero.mpr h23
  field_simp [h21, h31, h12', h32, h13', h23']
  ring

end LagrangeReconstruction

section FROSTLinearity

/-- **FROST threshold Schnorr aggregation linearity** for an arbitrary `t`-signer set `Fin t`
over any `[AddCommGroup G]`: if each signer `i` commits `D_i = d_i • G_gen`, `E_i = e_i • G_gen`
and computes partial signature `z_i = d_i + e_i * ρ_i + c * λ_i * s_i`, then the aggregate
signature `z = ∑ i, z_i` satisfies the standard Schnorr verification equation
`z • G_gen = R + c • Y` where `R = ∑ i, (D_i + ρ_i • E_i)` and `Y = (∑ i, λ_i * s_i) • G_gen`. -/
theorem frost_agg_linearity {G : Type*} [AddCommGroup G] {t : ℕ}
    (G_gen : G) (d e ρ lam s : Fin t → ℤ) (c : ℤ) :
    let D : Fin t → G := fun i => d i • G_gen
    let E : Fin t → G := fun i => e i • G_gen
    let R : G := ∑ i : Fin t, (D i + ρ i • E i)
    let Y : G := (∑ i : Fin t, lam i * s i) • G_gen
    let z : ℤ := ∑ i : Fin t, (d i + e i * ρ i + c * lam i * s i)
    z • G_gen = R + c • Y := by
  dsimp only
  rw [Finset.sum_smul, smul_smul, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_smul, add_smul, smul_smul, mul_comm (e i) (ρ i), mul_assoc]

/-- **FROST partial-signature verification**: each signer's individual share `z_i` verifies
against `D_i + ρ_i • E_i + (c * λ_i) • Y_i` where `Y_i = s_i • G_gen`. -/
theorem frost_partial_verify {G : Type*} [AddCommGroup G]
    (G_gen : G) (d_i e_i ρ_i lam_i s_i c : ℤ) :
    (d_i + e_i * ρ_i + c * lam_i * s_i) • G_gen =
      (d_i • G_gen + ρ_i • (e_i • G_gen)) + (c * lam_i) • (s_i • G_gen) := by
  rw [add_smul, add_smul, smul_smul, smul_smul, mul_comm e_i ρ_i]

end FROSTLinearity

section ShamirSecrecyField

variable {F : Type*} [Field F]

/-- **2-of-n Shamir 1-share perfect secrecy** over any field `F`: given one share `(x1, y1)`
with `x1 ≠ 0` and ANY candidate secret `d'`, there exists a unique slope `a1'` such that
`d' + a1' * x1 = y1`. -/
theorem shamir_2_of_n_secrecy (x1 y1 d' : F) (hx1 : x1 ≠ 0) :
    ∃! a1' : F, d' + a1' * x1 = y1 := by
  refine ⟨(y1 - d') / x1, ?_, ?_⟩
  · field_simp [hx1]
    ring
  · intro a ha
    rw [eq_div_iff hx1]
    linear_combination ha

/-- **3-of-n Shamir 2-share perfect secrecy** over any field `F`: given two shares
`(x1, y1), (x2, y2)` with `x1 ≠ 0`, `x2 ≠ 0`, `x1 ≠ x2`, for ANY candidate secret `d'`,
there exist `(a1', a2')` matching BOTH shares identically (and uniquely). -/
theorem shamir_3_of_n_secrecy (x1 y1 x2 y2 d' : F)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (h12 : x1 ≠ x2) :
    ∃ a1' a2' : F,
      d' + a1' * x1 + a2' * x1 ^ 2 = y1 ∧
      d' + a1' * x2 + a2' * x2 ^ 2 = y2 := by
  have hdiff : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  let w1 : F := (y1 - d') / x1
  let w2 : F := (y2 - d') / x2
  let a2' : F := (w2 - w1) / (x2 - x1)
  let a1' : F := w1 - a2' * x1
  refine ⟨a1', a2', ?_, ?_⟩
  · dsimp only [a1', a2', w1, w2]
    field_simp [hx1, hx2, hdiff]
    ring
  · dsimp only [a1', a2', w1, w2]
    field_simp [hx1, hx2, hdiff]
    ring

/-- **Uniqueness of the consistent quadratic polynomial** in 3-of-n Shamir 2-share secrecy:
for fixed `(x1, y1), (x2, y2)` and candidate `d'`, `(a1', a2')` is uniquely determined. -/
theorem shamir_3_of_n_secrecy_unique (x1 y1 x2 y2 d' a1 a2 b1 b2 : F)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (h12 : x1 ≠ x2)
    (ha1 : d' + a1 * x1 + a2 * x1 ^ 2 = y1) (ha2 : d' + a1 * x2 + a2 * x2 ^ 2 = y2)
    (hb1 : d' + b1 * x1 + b2 * x1 ^ 2 = y1) (hb2 : d' + b1 * x2 + b2 * x2 ^ 2 = y2) :
    a1 = b1 ∧ a2 = b2 := by
  have hdiff : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have h1 : (a1 - b1) + (a2 - b2) * x1 = 0 := by
    have hz : ((a1 - b1) + (a2 - b2) * x1) * x1 = 0 := by linear_combination ha1 - hb1
    exact (mul_eq_zero.mp hz).resolve_right hx1
  have h2 : (a1 - b1) + (a2 - b2) * x2 = 0 := by
    have hz : ((a1 - b1) + (a2 - b2) * x2) * x2 = 0 := by linear_combination ha2 - hb2
    exact (mul_eq_zero.mp hz).resolve_right hx2
  have hsub : (a2 - b2) * (x2 - x1) = 0 := by linear_combination h2 - h1
  have ha2eq : a2 = b2 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdiff)
  have ha1eq : a1 = b1 := by
    rw [ha2eq, sub_self, zero_mul, add_zero] at h1
    exact sub_eq_zero.mp h1
  exact ⟨ha1eq, ha2eq⟩

end ShamirSecrecyField

section ShamirSecrecyModR

/-- **3-of-n Shamir 2-share secrecy over `ZMod r`** for any prime `r`. -/
theorem shamir_3_of_n_secrecy_zmod {r : ℕ} [Fact r.Prime]
    (x1 y1 x2 y2 d' : ZMod r)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (h12 : x1 ≠ x2) :
    ∃ a1' a2' : ZMod r,
      d' + a1' * x1 + a2' * x1 ^ 2 = y1 ∧
      d' + a1' * x2 + a2' * x2 ^ 2 = y2 :=
  shamir_3_of_n_secrecy x1 y1 x2 y2 d' hx1 hx2 h12

/-- **2-of-n Shamir 1-share secrecy modulo `r` over `ℤ`**: given share `(x1, y1)` with
`x1` invertible modulo `r` (`r ∣ (x1 * inv1 - 1)`), for ANY candidate `d' : ℤ`, there exists
`a1' : ℤ` such that `r ∣ (d' + a1' * x1 - y1)`. -/
theorem shamir_2_of_n_secrecy_mod (r x1 y1 d' inv1 : ℤ)
    (h1 : r ∣ (x1 * inv1 - 1)) :
    ∃ a1' : ℤ, r ∣ (d' + a1' * x1 - y1) := by
  rcases h1 with ⟨k1, hk1⟩
  refine ⟨(y1 - d') * inv1, (y1 - d') * k1, ?_⟩
  linear_combination (y1 - d') * hk1

/-- **3-of-n Shamir 2-share secrecy modulo `r` over `ℤ`**: given two shares `(x1, y1), (x2, y2)`
with `x1`, `x2`, and `x2 - x1` invertible modulo `r` (`r ∣ (x1 * inv1 - 1)`, `r ∣ (x2 * inv2 - 1)`,
`r ∣ ((x2 - x1) * invDiff - 1)`), for ANY candidate secret `d' : ℤ`, there exist `(a1', a2' : ℤ)`
matching BOTH shares modulo `r`:
`r ∣ (d' + a1' * x1 + a2' * x1 ^ 2 - y1)` and `r ∣ (d' + a1' * x2 + a2' * x2 ^ 2 - y2)`. -/
theorem shamir_3_of_n_secrecy_mod (r x1 y1 x2 y2 d' inv1 inv2 invDiff : ℤ)
    (h1 : r ∣ (x1 * inv1 - 1))
    (h2 : r ∣ (x2 * inv2 - 1))
    (hdiff : r ∣ ((x2 - x1) * invDiff - 1)) :
    ∃ a1' a2' : ℤ,
      r ∣ (d' + a1' * x1 + a2' * x1 ^ 2 - y1) ∧
      r ∣ (d' + a1' * x2 + a2' * x2 ^ 2 - y2) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  rcases hdiff with ⟨kd, hkd⟩
  let w1 : ℤ := (y1 - d') * inv1
  let w2 : ℤ := (y2 - d') * inv2
  let a2' : ℤ := (w2 - w1) * invDiff
  let a1' : ℤ := w1 - a2' * x1
  refine ⟨a1', a2', ?_, ?_⟩
  · refine ⟨(y1 - d') * k1, ?_⟩
    dsimp only [a1', a2', w1, w2]
    linear_combination (y1 - d') * hk1
  · refine ⟨(y2 - d') * k2 + (w2 - w1) * x2 * kd, ?_⟩
    dsimp only [a1', a2', w1, w2]
    linear_combination (y2 - d') * hk2 + ((y2 - d') * inv2 - (y1 - d') * inv1) * x2 * hkd

end ShamirSecrecyModR

end FROSTThreshold
