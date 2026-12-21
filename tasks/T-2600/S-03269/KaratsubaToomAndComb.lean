import Mathlib

/-!
# Karatsuba (1962), Toom-Cook 3-Way (1963), Pairing-Tower `F_{p^2}`/`F_{p^6}` Arithmetic,
# and Lim-Lee (CRYPTO 1994) Fixed-Base Comb Scalar Multiplication

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Karatsuba (1962) & Pairing-Tower `F_{p^2}` / `F_{p^6}` Sub-Quadratic Multiplication**:
   - General radix Karatsuba 3-mul product identity (`karatsuba_mul_exact`).
   - Quadratic tower `F_{p^2} = F_p[u]/(u^2 - β)`: 3-mul Karatsuba (`karatsuba_fp2_mul_exact`),
     2-mul complex squaring (`fp2_complex_squaring_exact`, `fp2_neg_one_squaring_exact`),
     plus commutativity & associativity of `fp2Mul`.
   - Cubic tower `F_{p^6} = F_{p^2}[v]/(v^3 - ξ)` (exact `j = 0` BN/BLS12 pairing tower):
     6-mul Karatsuba-Ofman product (`karatsuba_fp6_mul_exact`), commutativity & associativity.
2. **Toom-Cook 3-Way (Toom-3, 1963) 5-Point Evaluation-Interpolation**:
   - Exact 5-point Bodrato evaluation (`{0, 1, -1, -2, ∞}`) and closed-form rational interpolation
     recovering all 5 product coefficients (`toom3_coeffs_exact`) and the full radix product
     (`toom3_radix_product_exact`) in 5 multiplications instead of 9 (any field with `2 ≠ 0, 3 ≠ 0`).
3. **Lim-Lee (CRYPTO 1994) / BGMW Fixed-Base `w`-Teeth `d`-Stride Comb Scalar Multiplication**:
   - Exact bit-matrix scalar decomposition (`comb_bit_matrix_decomp`) for every `s < 2 ^ (w * d)`.
   - Exact `d`-doubling, `d`-addition comb scalar multiplication loop (`lim_lee_comb_exact`).
-/

namespace KaratsubaToomComb

open scoped BigOperators

/-! ## Section 1: Karatsuba (1962) & Pairing-Tower F_{p^2} / F_{p^6} Arithmetic -/

/-- **Karatsuba (1962) 3-Multiplication Product Identity**:
    computes `(a0 + a1*B) * (b0 + b1*B)` with 3 multiplications `z0, z1, z2` instead of 4. -/
theorem karatsuba_mul_exact {R : Type*} [CommRing R] (a0 a1 b0 b1 B : R) :
    let z0 := a0 * b0
    let z2 := a1 * b1
    let z1 := (a0 + a1) * (b0 + b1)
    (a0 + a1 * B) * (b0 + b1 * B) = z0 + (z1 - z0 - z2) * B + z2 * B ^ 2 := by
  ring

/-- Schoolbook multiplication in the quadratic extension tower `F[u] / (u^2 - β)`. -/
def fp2Mul {R : Type*} [CommRing R] (β : R) (a b : R × R) : R × R :=
  (a.1 * b.1 + β * (a.2 * b.2), a.1 * b.2 + a.2 * b.1)

/-- Karatsuba 3-multiplication formula in `F[u] / (u^2 - β)`. -/
def fp2MulKaratsuba {R : Type*} [CommRing R] (β : R) (a b : R × R) : R × R :=
  let v0 := a.1 * b.1
  let v1 := a.2 * b.2
  let v2 := (a.1 + a.2) * (b.1 + b.2)
  (v0 + β * v1, v2 - v0 - v1)

/-- Karatsuba 3-mul `F_{p^2}` multiplication is algebraically identical to schoolbook `fp2Mul`. -/
theorem karatsuba_fp2_mul_exact {R : Type*} [CommRing R] (β : R) (a b : R × R) :
    fp2MulKaratsuba β a b = fp2Mul β a b := by
  unfold fp2MulKaratsuba fp2Mul
  exact Prod.ext (by ring) (by ring)

/-- 2-multiplication complex squaring in `F[u] / (u^2 - β)` (only `m1 = a.1*a.2` and
    `m2 = (a.1 + a.2)*(a.1 + β*a.2)`). -/
theorem fp2_complex_squaring_exact {R : Type*} [CommRing R] (β : R) (a : R × R) :
    let m1 := a.1 * a.2
    let m2 := (a.1 + a.2) * (a.1 + β * a.2)
    fp2Mul β a a = (m2 - (1 + β) * m1, 2 * m1) := by
  unfold fp2Mul
  exact Prod.ext (by ring) (by ring)

/-- BLS12-381 specialization (`β = -1`): `(a0 + a1*u)^2 = ((a0 + a1)*(a0 - a1), 2*a0*a1)` in 2 muls. -/
theorem fp2_neg_one_squaring_exact {R : Type*} [CommRing R] (a : R × R) :
    fp2Mul (-1) a a = ((a.1 + a.2) * (a.1 - a.2), 2 * a.1 * a.2) := by
  unfold fp2Mul
  exact Prod.ext (by ring) (by ring)

/-- `fp2Mul` is commutative and associative. -/
theorem fp2Mul_comm_assoc {R : Type*} [CommRing R] (β : R) (a b c : R × R) :
    fp2Mul β a b = fp2Mul β b a ∧ fp2Mul β (fp2Mul β a b) c = fp2Mul β a (fp2Mul β b c) := by
  unfold fp2Mul
  exact ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩

/-- Schoolbook multiplication in the cubic pairing-tower extension `E[v] / (v^3 - ξ)`
    (used in `j = 0` BN and BLS12 curves). -/
def fp6Mul {R : Type*} [CommRing R] (ξ : R) (a b : R × R × R) : R × R × R :=
  (a.1 * b.1 + ξ * (a.2.1 * b.2.2 + a.2.2 * b.2.1),
   a.1 * b.2.1 + a.2.1 * b.1 + ξ * (a.2.2 * b.2.2),
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

/-- Karatsuba-Ofman 6-multiplication formula in `E[v] / (v^3 - ξ)` (6 muls instead of 9). -/
def fp6MulKaratsuba {R : Type*} [CommRing R] (ξ : R) (a b : R × R × R) : R × R × R :=
  let v0 := a.1 * b.1
  let v1 := a.2.1 * b.2.1
  let v2 := a.2.2 * b.2.2
  let m01 := (a.1 + a.2.1) * (b.1 + b.2.1)
  let m02 := (a.1 + a.2.2) * (b.1 + b.2.2)
  let m12 := (a.2.1 + a.2.2) * (b.2.1 + b.2.2)
  (v0 + ξ * (m12 - v1 - v2),
   (m01 - v0 - v1) + ξ * v2,
   (m02 - v0 - v2) + v1)

/-- **Karatsuba-Ofman `F_{p^6}` 6-Mul Exactness**: identical to 9-mul schoolbook `fp6Mul`. -/
theorem karatsuba_fp6_mul_exact {R : Type*} [CommRing R] (ξ : R) (a b : R × R × R) :
    fp6MulKaratsuba ξ a b = fp6Mul ξ a b := by
  unfold fp6MulKaratsuba fp6Mul
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- `fp6Mul` is commutative and associative. -/
theorem fp6Mul_comm_assoc {R : Type*} [CommRing R] (ξ : R) (a b c : R × R × R) :
    fp6Mul ξ a b = fp6Mul ξ b a ∧ fp6Mul ξ (fp6Mul ξ a b) c = fp6Mul ξ a (fp6Mul ξ b c) := by
  unfold fp6Mul
  constructor
  · refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-! ## Section 2: Toom-Cook 3-Way (Toom-3, 1963) 5-Point Evaluation-Interpolation -/

/-- **Toom-3 (5-Point Bodrato Evaluation `{0, 1, -1, -2, ∞}`) Exact Coefficient Recovery**:
    over ANY field `F` with `2 ≠ 0` and `3 ≠ 0`, the 5 point products `r0, r1, rm1, rm2, rinf`
    uniquely interpolate ALL 5 product coefficients `(c0, c1, c2, c3, c4)` of
    `(a0 + a1*X + a2*X^2) * (b0 + b1*X + b2*X^2)` using ONLY 5 multiplications instead of 9. -/
theorem toom3_coeffs_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (a0 a1 a2 b0 b1 b2 : F) :
    let r0 := a0 * b0
    let r1 := (a0 + a1 + a2) * (b0 + b1 + b2)
    let rm1 := (a0 - a1 + a2) * (b0 - b1 + b2)
    let rm2 := (a0 - 2 * a1 + 4 * a2) * (b0 - 2 * b1 + 4 * b2)
    let rinf := a2 * b2
    let c0 := r0
    let c4 := rinf
    let c2 := (r1 + rm1) / 2 - r0 - rinf
    let c3 := (r1 + 3 * rm1 - rm2 - 3 * r0 + 12 * rinf) / 6
    let c1 := (r1 - rm1) / 2 - c3
    c0 = a0 * b0 ∧
    c1 = a0 * b1 + a1 * b0 ∧
    c2 = a0 * b2 + a1 * b1 + a2 * b0 ∧
    c3 = a1 * b2 + a2 * b1 ∧
    c4 = a2 * b2 := by
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  refine ⟨by ring, ?_, ?_, ?_, by ring⟩
  · field_simp [h2, h6]; ring
  · field_simp [h2]; ring
  · field_simp [h6]; ring

/-- **Toom-3 Radix Product Exactness**:
    recombining the 5 interpolated Toom-3 coefficients at radix `B` equals
    `(a0 + a1*B + a2*B^2) * (b0 + b1*B + b2*B^2)`. -/
theorem toom3_radix_product_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (a0 a1 a2 b0 b1 b2 B : F) :
    let r0 := a0 * b0
    let r1 := (a0 + a1 + a2) * (b0 + b1 + b2)
    let rm1 := (a0 - a1 + a2) * (b0 - b1 + b2)
    let rm2 := (a0 - 2 * a1 + 4 * a2) * (b0 - 2 * b1 + 4 * b2)
    let rinf := a2 * b2
    let c0 := r0
    let c4 := rinf
    let c2 := (r1 + rm1) / 2 - r0 - rinf
    let c3 := (r1 + 3 * rm1 - rm2 - 3 * r0 + 12 * rinf) / 6
    let c1 := (r1 - rm1) / 2 - c3
    (a0 + a1 * B + a2 * B ^ 2) * (b0 + b1 * B + b2 * B ^ 2) =
      c0 + c1 * B + c2 * B ^ 2 + c3 * B ^ 3 + c4 * B ^ 4 := by
  rcases toom3_coeffs_exact h2 h3 a0 a1 a2 b0 b1 b2 with ⟨hc0, hc1, hc2, hc3, hc4⟩
  dsimp only
  rw [hc0, hc1, hc2, hc3, hc4]
  ring

/-! ## Section 3: Lim-Lee (CRYPTO 1994) Fixed-Base Comb Scalar Multiplication -/

/-- Exact binary decomposition of any `s < 2^m`. -/
private lemma base2_decomp_exact :
    ∀ (m s : ℕ), s < 2 ^ m → ∑ k : Fin m, ((s / 2 ^ k.val) % 2) * 2 ^ k.val = s := by
  intro m
  induction m with
  | zero =>
    intro s hs
    simp only [pow_zero] at hs
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ m ih =>
    intro s hs
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv : s / 2 < 2 ^ m := by
      rw [pow_succ'] at hs; omega
    have hshift :
        ∑ i : Fin m, (s / 2 ^ (i.val + 1) % 2) * 2 ^ (i.val + 1) =
        2 * ∑ i : Fin m, ((s / 2) / 2 ^ i.val % 2) * 2 ^ i.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hpow : 2 ^ (i.val + 1) = 2 * 2 ^ i.val := by rw [pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul]
      ring
    rw [hshift, ih (s / 2) hdiv]
    omega

/-- **Lim-Lee Comb Bit-Matrix Scalar Decomposition**:
    for comb width `w` (teeth) and stride `d`, every scalar `s < 2 ^ (w * d)` equals
    `∑_{j < d} 2^j * (∑_{t < w} bit(s, t*d + j) * 2^(t*d))`. -/
theorem comb_bit_matrix_decomp (w d s : ℕ) (hs : s < 2 ^ (w * d)) :
    ∑ j : Fin d, 2 ^ j.val * (∑ t : Fin w, ((s / 2 ^ (t.val * d + j.val)) % 2) * 2 ^ (t.val * d)) = s := by
  have h1 :
      ∑ j : Fin d, 2 ^ j.val * (∑ t : Fin w, ((s / 2 ^ (t.val * d + j.val)) % 2) * 2 ^ (t.val * d)) =
      ∑ t : Fin w, ∑ j : Fin d, ((s / 2 ^ (t.val * d + j.val)) % 2) * 2 ^ (t.val * d + j.val) := by
    trans (∑ j : Fin d, ∑ t : Fin w, ((s / 2 ^ (t.val * d + j.val)) % 2) * 2 ^ (t.val * d + j.val))
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [pow_add]
      ring
    · exact Finset.sum_comm
  rw [h1]
  have hprod :
      (∑ t : Fin w, ∑ j : Fin d, ((s / 2 ^ (t.val * d + j.val)) % 2) * 2 ^ (t.val * d + j.val)) =
      ∑ p : Fin w × Fin d, ((s / 2 ^ (p.1.val * d + p.2.val)) % 2) * 2 ^ (p.1.val * d + p.2.val) :=
    (Fintype.sum_prod_type (fun p : Fin w × Fin d =>
      ((s / 2 ^ (p.1.val * d + p.2.val)) % 2) * 2 ^ (p.1.val * d + p.2.val))).symm
  rw [hprod]
  have hbij :
      (∑ p : Fin w × Fin d, ((s / 2 ^ (p.1.val * d + p.2.val)) % 2) * 2 ^ (p.1.val * d + p.2.val)) =
      ∑ k : Fin (w * d), ((s / 2 ^ k.val) % 2) * 2 ^ k.val := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    apply Finset.sum_congr rfl
    intro p _
    have hidx : (finProdFinEquiv p).val = p.1.val * d + p.2.val := by
      simp [finProdFinEquiv]
      ring
    rw [hidx]
  rw [hbij]
  exact base2_decomp_exact (w * d) s hs

/-- Precomputed Lim-Lee comb table entry for bitmask `bits : Fin w → ℕ` at fixed base `P`. -/
def combTableEntry {G : Type*} [AddCommGroup G] (P : G) (w d : ℕ) (bits : Fin w → ℕ) : G :=
  ∑ t : Fin w, (bits t) • ((2 ^ (t.val * d)) • P)

/-- `d`-step Lim-Lee comb doubling-and-lookup loop (`1` doubling + `1` table lookup per step,
    total `d` doublings and `d` additions instead of `w * d` doublings!). -/
def combHorner {G : Type*} [AddCommGroup G] (f : ℕ → G) : ℕ → G
  | 0 => 0
  | k + 1 => f 0 + 2 • combHorner (fun j => f (j + 1)) k

private lemma combHorner_eq_sum {G : Type*} [AddCommGroup G] :
    ∀ (m : ℕ) (f : ℕ → G), combHorner f m = ∑ j : Fin m, (2 ^ j.val) • f j.val := by
  intro m
  induction m with
  | zero => intro f; simp [combHorner]
  | succ m ih =>
    intro f
    unfold combHorner
    rw [ih (fun j => f (j + 1)), Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_nsmul, pow_succ]

private lemma sum_nsmul_local {α G : Type*} [AddCommGroup G] [DecidableEq α]
    (sFin : Finset α) (c : α → ℕ) (x : G) :
    (∑ i ∈ sFin, c i • x) = (∑ i ∈ sFin, c i) • x := by
  induction sFin using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ih, add_nsmul]

/-- **Lim-Lee (CRYPTO 1994) Fixed-Base Comb Scalar Multiplication Exactness**:
    for ANY base point `P` in ANY `[AddCommGroup G]`, comb width `w`, stride `d`, and scalar
    `s < 2 ^ (w * d)`, running `d` steps of `combHorner` over precomputed `combTableEntry` values
    computes the exact scalar multiple `s • P`. -/
theorem lim_lee_comb_exact {G : Type*} [AddCommGroup G] (P : G) (w d s : ℕ)
    (hs : s < 2 ^ (w * d)) :
    combHorner (fun j => combTableEntry P w d (fun t => (s / 2 ^ (t.val * d + j)) % 2)) d =
      s • P := by
  rw [combHorner_eq_sum]
  have hterm : ∀ j : Fin d,
      (2 ^ j.val) • combTableEntry P w d (fun t => (s / 2 ^ (t.val * d + j.val)) % 2) =
      (2 ^ j.val * ∑ t : Fin w, ((s / 2 ^ (t.val * d + j.val)) % 2) * 2 ^ (t.val * d)) • P := by
    intro j
    unfold combTableEntry
    have hinner : ∀ t : Fin w,
        ((s / 2 ^ (t.val * d + j.val)) % 2) • ((2 ^ (t.val * d)) • P) =
        (((s / 2 ^ (t.val * d + j.val)) % 2) * 2 ^ (t.val * d)) • P := by
      intro t
      rw [← mul_nsmul, mul_comm]
    simp_rw [hinner]
    rw [sum_nsmul_local, ← mul_nsmul, mul_comm]
  simp_rw [hterm]
  rw [sum_nsmul_local, comb_bit_matrix_decomp w d s hs]

end KaratsubaToomComb
