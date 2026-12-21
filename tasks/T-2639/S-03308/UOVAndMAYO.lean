import Mathlib

/-!
# Unbalanced Oil-and-Vinegar (UOV, 1999) & MAYO (NIST PQC Round 2)
# Multivariate Quadratic Signature Algebra in Lean 4 + Mathlib

Self-contained machine-checked formalization of the core algebraic structure of UOV
(Kipnis–Patarin–Goubin 1999) and MAYO (Beullens, SAC 2021 / NIST PQC Round 2) over ANY
commutative ring `F`:

1. **Quadratic Forms & Polar Bilinear Forms**:
   - Quadratic map `quadForm P x = ∑ i, ∑ j, x i * P i j * x j` and polar form
     `polarForm P x y = quadForm P (x + y) - quadForm P x - quadForm P y`.
   - Exact explicit polar expansion (`polarForm_eq_bilinear`):
     `polarForm P x y = ∑ i, ∑ j, (P i j + P j i) * x i * y j`.
   - Exact symmetry (`polarForm_symm`) and additivity (`polarForm_add_right`, `polarForm_add_left`).

2. **Unbalanced Oil-and-Vinegar (UOV) Trapdoor Algebra**:
   - **Total Isotropy of the Oil Subspace (`uov_oil_isotropic`)**: if `P` has zero oil×oil block
     (`∀ i j, isOil i → isOil j → P i j = 0`), then `quadForm P o = 0` for every oil vector `o`.
   - **UOV Vinegar-Linearization Theorem (`uov_vinegar_linearization`)**: for any vinegar vector `v`
     and oil vector `o`, `quadForm P (v + o) = quadForm P v + polarForm P v o`, which is
     EXACTLY AFFINE-LINEAR in `o`!
   - **UOV Public-Key Trapdoor Completeness (`uov_trapdoor_sign_verify`)**: with invertible
     secret linear map `T` (`T (T_inv x) = x`) and public key `P_pub s = quadForm P (T s)`, any
     signature `s = T_inv (v + o)` satisfying the linear system `polarForm P v o = t - quadForm P v`
     verifies EXACTLY (`P_pub s = t`).

3. **MAYO (Whipping-Up-UOV, NIST PQC Round 2) Algebraic Linearization**:
   - **Cross-Oil Polar Vanishing (`mayo_oil_cross_polar_zero`)**: for ANY two oil vectors
     `o1, o2` in the isotropic oil subspace `O`, `polarForm P o1 o2 = 0`!
   - **MAYO Whipped Quadratic Cross-Term Linearization (`mayo_cross_term_linear`)**:
     `polarForm P (v1 + o1) (v2 + o2) = polarForm P v1 v2 + polarForm P v1 o2 + polarForm P o1 v2`,
     eliminating ALL quadratic `o1 * o2` cross terms!
   - **MAYO Full `k`-Copy Whipped Map Linearization (`mayo_whipped_map_linear`)**:
     for arbitrary `k` vinegar-oil vectors `s_a = v_a + o_a` and arbitrary mixing weights
     `E_diag, E_cross`, the whipped MAYO quadratic map equals a constant vinegar term plus an
     EXACTLY LINEAR combination in `(o_1, ..., o_k)`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace UOVMAYO

/-! ### Section 1: Quadratic Forms & Polar Forms over Arbitrary Commutative Rings -/

/-- Homogeneous quadratic form `Q_P(x) = ∑ i, ∑ j, x i * P i j * x j`. -/
def quadForm {F : Type*} [CommRing F] {n : ℕ}
    (P : Fin n → Fin n → F) (x : Fin n → F) : F :=
  ∑ i : Fin n, ∑ j : Fin n, x i * P i j * x j

/-- Polar bilinear form `P'(x, y) = Q_P(x + y) - Q_P(x) - Q_P(y)`. -/
def polarForm {F : Type*} [CommRing F] {n : ℕ}
    (P : Fin n → Fin n → F) (x y : Fin n → F) : F :=
  quadForm P (x + y) - quadForm P x - quadForm P y

/-- **Explicit Bilinear Expansion of the Polar Form**:
    `polarForm P x y = ∑ i, ∑ j, (P i j + P j i) * x i * y j`. -/
theorem polarForm_eq_bilinear {F : Type*} [CommRing F] {n : ℕ}
    (P : Fin n → Fin n → F) (x y : Fin n → F) :
    polarForm P x y = ∑ i : Fin n, ∑ j : Fin n, (P i j + P j i) * x i * y j := by
  unfold polarForm quadForm
  have h1 : (∑ i : Fin n, ∑ j : Fin n, (x + y) i * P i j * (x + y) j) -
      (∑ i : Fin n, ∑ j : Fin n, x i * P i j * x j) -
      (∑ i : Fin n, ∑ j : Fin n, y i * P i j * y j) =
      (∑ i : Fin n, ∑ j : Fin n, x i * P i j * y j) +
      (∑ i : Fin n, ∑ j : Fin n, y i * P i j * x j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [h1]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, y i * P i j * x j) =
      (∑ i : Fin n, ∑ j : Fin n, x i * P j i * y j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Polar Form Symmetry**: `polarForm P x y = polarForm P y x`. -/
theorem polarForm_symm {F : Type*} [CommRing F] {n : ℕ}
    (P : Fin n → Fin n → F) (x y : Fin n → F) :
    polarForm P x y = polarForm P y x := by
  unfold polarForm
  rw [add_comm x y]
  ring

/-- **Polar Form Right-Additivity**: `polarForm P x (y1 + y2) = polarForm P x y1 + polarForm P x y2`. -/
theorem polarForm_add_right {F : Type*} [CommRing F] {n : ℕ}
    (P : Fin n → Fin n → F) (x y1 y2 : Fin n → F) :
    polarForm P x (y1 + y2) = polarForm P x y1 + polarForm P x y2 := by
  rw [polarForm_eq_bilinear, polarForm_eq_bilinear, polarForm_eq_bilinear,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by
    simp only [Pi.add_apply]
    ring

/-- **Polar Form Left-Additivity**: `polarForm P (x1 + x2) y = polarForm P x1 y + polarForm P x2 y`. -/
theorem polarForm_add_left {F : Type*} [CommRing F] {n : ℕ}
    (P : Fin n → Fin n → F) (x1 x2 y : Fin n → F) :
    polarForm P (x1 + x2) y = polarForm P x1 y + polarForm P x2 y := by
  rw [polarForm_symm, polarForm_add_right, polarForm_symm P y x1, polarForm_symm P y x2]

/-! ### Section 2: Unbalanced Oil-and-Vinegar (UOV) Trapdoor Algebra -/

/-- **UOV Total Isotropy of the Oil Subspace**:
    if `P` has zero oil×oil block (`∀ i j, isOil i → isOil j → P i j = 0`), then for EVERY
    oil vector `o` (`∀ i, ¬ isOil i → o i = 0`), `quadForm P o = 0`. -/
theorem uov_oil_isotropic {F : Type*} [CommRing F] {n : ℕ}
    (isOil : Fin n → Prop) (P : Fin n → Fin n → F)
    (hP_oil : ∀ i j, isOil i → isOil j → P i j = 0)
    (o : Fin n → F) (ho : ∀ i, ¬ isOil i → o i = 0) :
    quadForm P o = 0 := by
  unfold quadForm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : isOil i
  · by_cases hj : isOil j
    · rw [hP_oil i j hi hj, mul_zero, zero_mul]
    · rw [ho j hj, mul_zero]
  · rw [ho i hi, zero_mul, zero_mul]

/-- **UOV Vinegar-Linearization Theorem**:
    fixing ANY vinegar vector `v`, `quadForm P (v + o) = quadForm P v + polarForm P v o` for
    EVERY oil vector `o` — reducing UOV signing to a single linear system in `o`! -/
theorem uov_vinegar_linearization {F : Type*} [CommRing F] {n : ℕ}
    (isOil : Fin n → Prop) (P : Fin n → Fin n → F)
    (hP_oil : ∀ i j, isOil i → isOil j → P i j = 0)
    (v o : Fin n → F) (ho : ∀ i, ¬ isOil i → o i = 0) :
    quadForm P (v + o) = quadForm P v + polarForm P v o := by
  have hQ0 : quadForm P o = 0 := uov_oil_isotropic isOil P hP_oil o ho
  unfold polarForm
  rw [hQ0]
  ring

/-- **UOV Public-Key Trapdoor Signing Completeness**:
    with secret linear bijection `T, T_inv` (`T (T_inv x) = x`) and public key
    `P_pub s = quadForm P (T s)`, any signature `s = T_inv (v + o)` solving the linear oil
    equation `polarForm P v o = target - quadForm P v` verifies EXACTLY (`P_pub s = target`). -/
theorem uov_trapdoor_sign_verify {F : Type*} [CommRing F] {n : ℕ}
    (isOil : Fin n → Prop) (P : Fin n → Fin n → F)
    (hP_oil : ∀ i j, isOil i → isOil j → P i j = 0)
    (T T_inv : (Fin n → F) → (Fin n → F))
    (hT : ∀ x, T (T_inv x) = x)
    (v o : Fin n → F) (ho : ∀ i, ¬ isOil i → o i = 0)
    (target : F) (hlin : polarForm P v o = target - quadForm P v) :
    quadForm P (T (T_inv (v + o))) = target := by
  rw [hT, uov_vinegar_linearization isOil P hP_oil v o ho, hlin]
  ring

/-! ### Section 3: MAYO (NIST PQC Round 2) Whipped-Up UOV Linearization -/

/-- **MAYO Cross-Oil Polar Vanishing**:
    for ANY two oil vectors `o1, o2` supported on the isotropic oil subspace,
    `polarForm P o1 o2 = 0`! -/
theorem mayo_oil_cross_polar_zero {F : Type*} [CommRing F] {n : ℕ}
    (isOil : Fin n → Prop) (P : Fin n → Fin n → F)
    (hP_oil : ∀ i j, isOil i → isOil j → P i j = 0)
    (o1 o2 : Fin n → F)
    (ho1 : ∀ i, ¬ isOil i → o1 i = 0) (ho2 : ∀ i, ¬ isOil i → o2 i = 0) :
    polarForm P o1 o2 = 0 := by
  rw [polarForm_eq_bilinear]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : isOil i
  · by_cases hj : isOil j
    · rw [hP_oil i j hi hj, hP_oil j i hj hi, add_zero, zero_mul, zero_mul]
    · rw [ho2 j hj, mul_zero]
  · rw [ho1 i hi, mul_zero, zero_mul]

/-- **MAYO Cross-Term Linearization**:
    for ANY vinegar vectors `v1, v2` and ANY oil vectors `o1, o2`,
    `polarForm P (v1 + o1) (v2 + o2) = polarForm P v1 v2 + polarForm P v1 o2 + polarForm P o1 v2`,
    with the quadratic `polarForm P o1 o2` term vanishing identically! -/
theorem mayo_cross_term_linear {F : Type*} [CommRing F] {n : ℕ}
    (isOil : Fin n → Prop) (P : Fin n → Fin n → F)
    (hP_oil : ∀ i j, isOil i → isOil j → P i j = 0)
    (v1 v2 o1 o2 : Fin n → F)
    (ho1 : ∀ i, ¬ isOil i → o1 i = 0) (ho2 : ∀ i, ¬ isOil i → o2 i = 0) :
    polarForm P (v1 + o1) (v2 + o2) =
      polarForm P v1 v2 + polarForm P v1 o2 + polarForm P o1 v2 := by
  rw [polarForm_add_left, polarForm_add_right, polarForm_add_right,
      mayo_oil_cross_polar_zero isOil P hP_oil o1 o2 ho1 ho2]
  ring

/-- **MAYO Full `k`-Copy Whipped Quadratic Map Linearization**:
    given `k` vinegar-oil vectors `s a = v a + o a` (`o a` in the oil subspace) and arbitrary
    diagonal/cross mixing coefficients `E_diag : Fin k → F`, `E_cross : Fin k → Fin k → F`,
    the whipped MAYO map
    `∑ a, E_diag a * quadForm P (v a + o a) + ∑ a, ∑ b, E_cross a b * polarForm P (v a + o a) (v b + o b)`
    splits EXACTLY into a pure vinegar constant plus a strictly linear function of `(o_1, ..., o_k)`! -/
theorem mayo_whipped_map_linear {F : Type*} [CommRing F] {n k : ℕ}
    (isOil : Fin n → Prop) (P : Fin n → Fin n → F)
    (hP_oil : ∀ i j, isOil i → isOil j → P i j = 0)
    (v o : Fin k → Fin n → F)
    (ho : ∀ a : Fin k, ∀ i : Fin n, ¬ isOil i → o a i = 0)
    (E_diag : Fin k → F) (E_cross : Fin k → Fin k → F) :
    (∑ a : Fin k, E_diag a * quadForm P (v a + o a)) +
    (∑ a : Fin k, ∑ b : Fin k, E_cross a b * polarForm P (v a + o a) (v b + o b)) =
    ((∑ a : Fin k, E_diag a * quadForm P (v a)) +
     (∑ a : Fin k, ∑ b : Fin k, E_cross a b * polarForm P (v a) (v b))) +
    ((∑ a : Fin k, E_diag a * polarForm P (v a) (o a)) +
     (∑ a : Fin k, ∑ b : Fin k,
       E_cross a b * (polarForm P (v a) (o b) + polarForm P (o a) (v b)))) := by
  have hdiag : (∑ a : Fin k, E_diag a * quadForm P (v a + o a)) =
      (∑ a : Fin k, E_diag a * quadForm P (v a)) +
      (∑ a : Fin k, E_diag a * polarForm P (v a) (o a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [uov_vinegar_linearization isOil P hP_oil (v a) (o a) (ho a)]
    ring
  have hcross : (∑ a : Fin k, ∑ b : Fin k, E_cross a b * polarForm P (v a + o a) (v b + o b)) =
      (∑ a : Fin k, ∑ b : Fin k, E_cross a b * polarForm P (v a) (v b)) +
      (∑ a : Fin k, ∑ b : Fin k,
        E_cross a b * (polarForm P (v a) (o b) + polarForm P (o a) (v b))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mayo_cross_term_linear isOil P hP_oil (v a) (v b) (o a) (o b) (ho a) (ho b)]
    ring
  rw [hdiag, hcross]
  ring

end UOVMAYO
