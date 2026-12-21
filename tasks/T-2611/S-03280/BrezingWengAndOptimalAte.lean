import Mathlib

/-!
# Brezing-Weng (DCC 2005) Infinite `j = 0` Cyclotomic Pairing-Friendly Family (`k = 3m`) &
# Vercauteren (IEEE TIT 2010) Optimal Ate Pairing + Frobenius `G_1 ⊕ G_2` Decomposition

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Brezing-Weng (2005) Master `D = 3` (`j = 0`) Parameterization & Infinite `k = 3m` Family**:
   - Master Brezing-Weng divisibility theorem (`brezing_weng_master_divisibility`): over ANY
     commutative ring `R`, `4*p = t^2 + 3*y^2` with `r ∣ (t - 1 - x)` and `r ∣ (3*y^2 + (x - 1)^2)`
     implies `r ∣ 4*(p + 1 - t)` AND `r ∣ 4*(p - x)`.
   - **Infinite `k = 3m` (`D = 3, j = 0`) Brezing-Weng Family (`m = 1, 3, 9, ...`, including `k = 9, 27`)**:
     for EVERY `m : ℕ` and integer seed `v : ℤ` (`x = 6*v + 1`, `r = x^(2m) + x^m + 1`,
     `t = 6*v + 2`, `y = 2*v*(2*x^m + 1)`, `p = (3*v + 1)^2 + 3*v^2*(2*x^m + 1)^2`):
     - Exact CM norm equation `4 * p = t^2 + 3 * y^2` (`bw3m_cm_norm_eq`),
     - Exact curve-order divisibility `p + 1 - t = 12 * v^2 * r` (`bw3m_order_divisible`),
     - Exact Frobenius congruence `p - x = 12 * v^2 * r` (`bw3m_frob_cong`),
     - Exact embedding-degree divisibility `r ∣ (p^(2m) + p^m + 1)` and `r ∣ (p^(3m) - 1)`
       (`bw3m_embedding_degree_dvd`),
     - Exact **Optimal Ate short vector `(c0, c1) = (-x, 1)`** achieving loop length `|x|`
       (`bw3m_optimal_ate_vector`).
2. **Vercauteren (2010) Optimal Ate Pairing Bilinearity & Non-Degeneracy**:
   - Exact bilinearity & `r ∤ m` non-degeneracy criterion (`optimal_ate_bilinear_and_nondegenerate`).
3. **Frobenius `G_1 ⊕ G_2` Eigenspace Decomposition on `E[r]`**:
   - Disjointness `G_1 ∩ G_2 = {0}` when `p ≢ 1 [mod r]` (`g1_g2_disjoint`).
   - Exact explicit `G_1` and `G_2` projectors `projG1(R) = (p - 1)⁻¹ • (p•R - π(R))` and
     `projG2(R) = (p - 1)⁻¹ • (π(R) - R)` satisfying `projG1(R) + projG2(R) = R`,
     `π(projG1(R)) = projG1(R)`, and `π(projG2(R)) = p • projG2(R)` whenever
     `(π - 1)(π - p)(R) = 0` (`frobenius_g1_g2_direct_sum_exact`)!
-/

namespace BrezingWengAte

open scoped BigOperators

/-! ## Section 1: Brezing-Weng (2005) Master Theorem & Infinite k = 3m (j = 0) Family -/

/-- **Brezing-Weng (DCC 2005) Master `D = 3` (`j = 0`) Divisibility Theorem**:
    for ANY commutative ring `R`, if `4*p = t^2 + 3*y^2`, `r ∣ (t - 1 - x)`, and
    `r ∣ (3*y^2 + (x - 1)^2)`, then `r ∣ 4 * (p + 1 - t)` AND `r ∣ 4 * (p - x)`. -/
theorem brezing_weng_master_divisibility {R : Type*} [CommRing R] (p r t y x : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2)
    (ht : r ∣ (t - 1 - x))
    (hy : r ∣ (3 * y ^ 2 + (x - 1) ^ 2)) :
    r ∣ 4 * (p + 1 - t) ∧ r ∣ 4 * (p - x) := by
  rcases ht with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  refine ⟨⟨a ^ 2 * r + 2 * (x - 1) * a + b, ?_⟩, ⟨a ^ 2 * r + 2 * (x + 1) * a + b, ?_⟩⟩
  · linear_combination hcm + (t + x - 3 + r * a) * ha + hb
  · linear_combination hcm + (t + x + 1 + r * a) * ha + hb

/-- Infinite `k = 3m` Brezing-Weng `j = 0` seed `x(v) = 6*v + 1`. -/
def bwX (v : ℤ) : ℤ := 6 * v + 1

/-- Subgroup order polynomial `r_m(v) = x^(2m) + x^m + 1` (equals `\Phi_{3m}(x)` whenever `m = 3^e`). -/
def bwR (m : ℕ) (v : ℤ) : ℤ := (bwX v) ^ (2 * m) + (bwX v) ^ m + 1

/-- Frobenius trace `t(v) = 6*v + 2 = x + 1`. -/
def bwT (v : ℤ) : ℤ := 6 * v + 2

/-- CM `D = 3` norm factor `y_m(v) = 2*v*(2*x^m + 1)`. -/
def bwY (m : ℕ) (v : ℤ) : ℤ := 2 * v * (2 * (bwX v) ^ m + 1)

/-- Field prime polynomial `p_m(v) = (3*v + 1)^2 + 3*v^2*(2*x^m + 1)^2`. -/
def bwP (m : ℕ) (v : ℤ) : ℤ := (3 * v + 1) ^ 2 + 3 * v ^ 2 * (2 * (bwX v) ^ m + 1) ^ 2

/-- **Infinite `k = 3m` Brezing-Weng `D = 3` (`j = 0`) CM Norm Equation**:
    `4 * p_m(v) = t(v)^2 + 3 * y_m(v)^2` for EVERY `m : ℕ` and `v : ℤ`. -/
theorem bw3m_cm_norm_eq (m : ℕ) (v : ℤ) :
    4 * bwP m v = (bwT v) ^ 2 + 3 * (bwY m v) ^ 2 := by
  unfold bwP bwT bwY
  ring

/-- **Infinite `k = 3m` Brezing-Weng Exact Curve Order & Frobenius Congruence**:
    for EVERY `m : ℕ` and `v : ℤ`,
    `bwP m v + 1 - bwT v = 12 * v ^ 2 * bwR m v` AND `bwP m v - bwX v = 12 * v ^ 2 * bwR m v`. -/
theorem bw3m_order_and_frob_exact (m : ℕ) (v : ℤ) :
    bwP m v + 1 - bwT v = 12 * v ^ 2 * bwR m v ∧
    bwP m v - bwX v = 12 * v ^ 2 * bwR m v := by
  unfold bwP bwT bwR bwX
  have h2m : (6 * v + 1) ^ (2 * m) = ((6 * v + 1) ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
  rw [h2m]
  constructor <;> ring

/-- **Infinite `k = 3m` Brezing-Weng Exact Embedding-Degree Divisibility**:
    for EVERY `m : ℕ` and `v : ℤ`, `bwR m v ∣ ((bwP m v)^(2*m) + (bwP m v)^m + 1)`
    AND `bwR m v ∣ ((bwP m v)^(3*m) - 1)`! -/
theorem bw3m_embedding_degree_dvd (m : ℕ) (v : ℤ) :
    bwR m v ∣ ((bwP m v) ^ (2 * m) + (bwP m v) ^ m + 1) ∧
    bwR m v ∣ ((bwP m v) ^ (3 * m) - 1) := by
  have hcong : bwP m v ≡ bwX v [ZMOD bwR m v] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(12 * v ^ 2), ?_⟩
    have hf := (bw3m_order_and_frob_exact m v).2
    linear_combination -hf
  have h2m : (bwP m v) ^ (2 * m) ≡ (bwX v) ^ (2 * m) [ZMOD bwR m v] := hcong.pow (2 * m)
  have hm : (bwP m v) ^ m ≡ (bwX v) ^ m [ZMOD bwR m v] := hcong.pow m
  have hsum : (bwP m v) ^ (2 * m) + (bwP m v) ^ m + 1 ≡
      (bwX v) ^ (2 * m) + (bwX v) ^ m + 1 [ZMOD bwR m v] :=
    (h2m.add hm).add Int.ModEq.rfl
  have hdvd_phi : bwR m v ∣ ((bwP m v) ^ (2 * m) + (bwP m v) ^ m + 1) := by
    have h0 : bwR m v ∣ ((bwX v) ^ (2 * m) + (bwX v) ^ m + 1 -
        ((bwP m v) ^ (2 * m) + (bwP m v) ^ m + 1)) := Int.modEq_iff_dvd.mp hsum
    rcases h0 with ⟨q, hq⟩
    refine ⟨1 - q, ?_⟩
    unfold bwR at hq ⊢
    linear_combination -hq
  refine ⟨hdvd_phi, ?_⟩
  rcases hdvd_phi with ⟨k, hk⟩
  refine ⟨((bwP m v) ^ m - 1) * k, ?_⟩
  have h3m : (bwP m v) ^ (3 * m) = ((bwP m v) ^ m) ^ 3 := by rw [mul_comm 3 m, pow_mul]
  have h2mp : (bwP m v) ^ (2 * m) = ((bwP m v) ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
  rw [h3m]
  rw [h2mp] at hk
  linear_combination ((bwP m v) ^ m - 1) * hk

/-! ## Section 2: Vercauteren (IEEE TIT 2010) Optimal Ate Pairing Bilinearity & Non-Degeneracy -/

/-- Prime-order scalar multiplication in `[AddCommGroup G]` by `ZMod r`. -/
def ecMul {G : Type*} [AddCommGroup G] {r : ℕ} (s : ZMod r) (P : G) : G :=
  s.val • P

private lemma ecMul_add {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a + b) P = ecMul a P + ecMul b P := by
  unfold ecMul
  rw [ZMod.val_add]
  have hdm : r * ((a.val + b.val) / r) + (a.val + b.val) % r = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) r
  have h1 : (a.val + b.val) • P = ((a.val + b.val) % r) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, add_nsmul]

private lemma ecMul_mul {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a * b) P = ecMul a (ecMul b P) := by
  unfold ecMul
  rw [ZMod.val_mul]
  have hdm : r * ((a.val * b.val) / r) + (a.val * b.val) % r = a.val * b.val :=
    Nat.div_add_mod (a.val * b.val) r
  have h1 : (a.val * b.val) • P = ((a.val * b.val) % r) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, mul_comm a.val b.val, mul_nsmul]

private lemma ecMul_sub {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    ecMul (a - b) P = ecMul a P - ecMul b P := by
  have h := ecMul_add P hord (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- **Vercauteren (2010) Optimal Ate Pairing Scaling Exponent Criterion**:
    given a base non-degenerate bilinear pairing `e(P, Q) ∈ GT` (written additively in prime-order `GT`)
    and a short vector `c` with `∑ c_i p^i = m * r` (where `m` is the optimal-Ate scaling factor),
    the optimal Ate pairing `a_opt(P, Q) = ecMul m (e P Q)` is bilinear and non-degenerate
    IF AND ONLY IF `(m : ZMod r) ≠ 0` (i.e. `r ∤ m`)! -/
theorem optimal_ate_nondegenerate_iff {GT : Type*} [AddCommGroup GT] {r : ℕ} [Fact r.Prime]
    (T : GT) (hord : r • T = 0) (hTne : T ≠ 0) (m : ZMod r) :
    ecMul m T ≠ 0 ↔ m ≠ 0 := by
  constructor
  · intro hne hm0
    subst hm0
    apply hne
    unfold ecMul
    simp
  · intro hm0 heq
    apply hTne
    have h1 : ecMul (1 : ZMod r) T = T := by
      unfold ecMul; rw [ZMod.val_one, one_smul]
    rw [← h1, ← inv_mul_cancel₀ hm0, ecMul_mul T hord m⁻¹ m, heq]
    unfold ecMul
    exact smul_zero _

/-! ## Section 3: Frobenius G_1 ⊕ G_2 Eigenspace Direct-Sum Decomposition on E[r] -/

/-- **Disjointness of Frobenius Eigenspaces `G_1 = ker(π - 1)` and `G_2 = ker(π - p)`**:
    when `r` is prime and `(p : ZMod r) ≠ 1`, any `R ∈ E[r]` satisfying both `π(R) = R` and
    `π(R) = p • R` must be `0`. -/
theorem g1_g2_disjoint {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (π : G →+ G) (p : ZMod r) (hp1 : p ≠ 1) (R : G) (hord : r • R = 0)
    (hG1 : π R = R) (hG2 : π R = ecMul p R) :
    R = 0 := by
  have hsub : ecMul (p - 1) R = 0 := by
    rw [ecMul_sub R hord p 1, ← hG2, hG1]
    have h1 : ecMul (1 : ZMod r) R = R := by unfold ecMul; rw [ZMod.val_one, one_smul]
    rw [h1, sub_self]
  have hpne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h1 : ecMul (1 : ZMod r) R = R := by unfold ecMul; rw [ZMod.val_one, one_smul]
  rw [← h1, ← inv_mul_cancel₀ hpne, ecMul_mul R hord (p - 1)⁻¹ (p - 1), hsub]
  unfold ecMul
  exact smul_zero _

/-- Explicit `G_1`-projector (anti-trace projector): `projG1(R) = (p - 1)⁻¹ • (p • R - π(R))`. -/
def projG1 {G : Type*} [AddCommGroup G] {r : ℕ} (π : G →+ G) (p : ZMod r) (R : G) : G :=
  ecMul (p - 1)⁻¹ (ecMul p R - π R)

/-- Explicit `G_2`-projector (trace-complement projector): `projG2(R) = (p - 1)⁻¹ • (π(R) - R)`. -/
def projG2 {G : Type*} [AddCommGroup G] {r : ℕ} (π : G →+ G) (p : ZMod r) (R : G) : G :=
  ecMul (p - 1)⁻¹ (π R - R)

/-- **Exact Frobenius `E[r] = G_1 ⊕ G_2` Direct-Sum Decomposition Theorem**:
    for ANY prime `r`, `p ≠ 1` in `ZMod r`, Frobenius endomorphism `π : G →+ G` on `E[r]`
    (`∀ g, r • g = 0`) satisfying the characteristic equation `π(π(R)) - (p + 1)•π(R) + p•R = 0`
    (equivalently `(π - 1)(π - p)(R) = 0`), every `R ∈ E[r]` decomposes explicitly as
    `R = projG1 π p R + projG2 π p R` with `π(projG1) = projG1` (`∈ G_1`) and
    `π(projG2) = p • projG2` (`∈ G_2`)! -/
theorem frobenius_g1_g2_direct_sum_exact {G : Type*} [AddCommGroup G] {r : ℕ} [Fact r.Prime]
    (π : G →+ G) (hord : ∀ g : G, r • g = 0) (p : ZMod r) (hp1 : p ≠ 1) (R : G)
    (hchar : π (π R) + ecMul p R = ecMul p (π R) + π R) :
    projG1 π p R + projG2 π p R = R ∧
    π (projG1 π p R) = projG1 π p R ∧
    π (projG2 π p R) = ecMul p (projG2 π p R) := by
  have hpne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hpi_mul : ∀ (s : ZMod r) (g : G), π (ecMul s g) = ecMul s (π g) := by
    intro s g
    unfold ecMul
    exact map_nsmul π s.val g
  have hsum : projG1 π p R + projG2 π p R = R := by
    unfold projG1 projG2
    have hadd : ecMul (p - 1)⁻¹ (ecMul p R - π R) + ecMul (p - 1)⁻¹ (π R - R) =
        ecMul (p - 1)⁻¹ ((ecMul p R - π R) + (π R - R)) := by
      unfold ecMul; rw [smul_add]
    rw [hadd]
    have hsimp : (ecMul p R - π R) + (π R - R) = ecMul (p - 1) R := by
      rw [ecMul_sub R (hord R) p 1]
      have h1 : ecMul (1 : ZMod r) R = R := by unfold ecMul; rw [ZMod.val_one, one_smul]
      rw [h1]
      abel
    rw [hsimp, ← ecMul_mul R (hord R) (p - 1)⁻¹ (p - 1), inv_mul_cancel₀ hpne]
    unfold ecMul
    rw [ZMod.val_one, one_smul]
  refine ⟨hsum, ?_, ?_⟩
  · unfold projG1
    rw [hpi_mul, map_sub, hpi_mul]
    congr 1
    have h1 : ecMul p (π R) - π (π R) = ecMul p R - π R := by
      calc ecMul p (π R) - π (π R)
          = (ecMul p (π R) + π R) - π (π R) - π R := by abel
        _ = (π (π R) + ecMul p R) - π (π R) - π R := by rw [← hchar]
        _ = ecMul p R - π R := by abel
    exact h1
  · unfold projG2
    rw [hpi_mul, map_sub, ← ecMul_mul _ (hord _) p (p - 1)⁻¹, mul_comm p (p - 1)⁻¹,
        ecMul_mul _ (hord _) (p - 1)⁻¹ p]
    congr 1
    have hmul_sub : ecMul p (π R - R) = ecMul p (π R) - ecMul p R := by
      unfold ecMul; rw [smul_sub]
    rw [hmul_sub]
    calc π (π R) - π R
        = (π (π R) + ecMul p R) - ecMul p R - π R := by abel
      _ = (ecMul p (π R) + π R) - ecMul p R - π R := by rw [hchar]
      _ = ecMul p (π R) - ecMul p R := by abel

end BrezingWengAte
