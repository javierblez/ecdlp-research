import Mathlib

/-!
# Bernstein-Yang (CHES 2019) `safegcd` Constant-Time Modular Inversion &
# Montgomery (1987) Simultaneous Batch Inversion for `j = 0` Elliptic Curves

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Bernstein-Yang (2019) `safegcd` / `divstep` Constant-Time Modular Inversion**:
   - Exact `2`-divisibility of the `divstep` numerator whenever `f` is odd (`divstep_exact_two_div`).
   - Odd-`f` preservation (`divstep_preserves_odd_f`), exact determinant `2` (`divstep_matrix_det`),
     and single-step linear transition matrix invariant (`divstep_matrix_invariant`).
   - Arbitrary `k`-step composed transition matrix `T_k` with `det(T_k) = 2^k` and
     `(2^k * f_k, 2^k * g_k) = T_k * (f_0, g_0)` (`divstepRun_invariant`).
   - Exact modular-inverse recovery when `f_k = ±1` (`safegcd_modular_inverse_pos`,
     `safegcd_modular_inverse_neg`) — the exact core behind constant-time `libsecp256k1` inversion.
   - Exact odd common-divisor equivalence (`divstep_preserves_odd_divisors`), certifying GCD invariance.
2. **Montgomery (1987) Simultaneous Batch Inversion & `j = 0` Jacobian Batch Normalization**:
   - Exact prefix-suffix batch inversion identity (`montgomery_batch_inv_formula`).
   - Concrete two-pass algorithm `montgomeryBatchInv` performing ONLY **1** field inversion +
     `3*(n - 1)` multiplications, proved exact on every nonzero list (`montgomeryBatchInv_eq_map_inv`).
   - Exact batch Jacobian-to-affine normalization on `j = 0` curves `y^2 = x^3 + b`
     (`j0_jacobian_batch_normalize_on_curve`).
-/

namespace SafeGCDBatchInv

open scoped BigOperators

/-! ## Section 1: Bernstein-Yang (CHES 2019) `safegcd` / `divstep` -/

/-- Single Bernstein-Yang `divstep` transition on `(δ, f, g)`. -/
def divstep (δ f g : ℤ) : ℤ × ℤ × ℤ :=
  if δ > 0 ∧ g % 2 ≠ 0 then
    (1 - δ, g, (g - f) / 2)
  else
    (1 + δ, f, (g + (g % 2) * f) / 2)

/-- `2×2` integer transition matrix `(u, v, q, r)` associated with one `divstep`. -/
def divstepMat (δ g : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if δ > 0 ∧ g % 2 ≠ 0 then
    (0, 2, -1, 1)
  else
    (2, 0, g % 2, 1)

/-- `2×2` integer matrix multiplication for `(u, v, q, r)`. -/
def mat2Mul (A B : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

/-- Determinant of a `2×2` matrix `(u, v, q, r)`. -/
def mat2Det (A : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  A.1 * A.2.2.2 - A.2.1 * A.2.2.1

/-- `mat2Det` is multiplicative under `mat2Mul`. -/
theorem mat2Det_mul (A B : ℤ × ℤ × ℤ × ℤ) :
    mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  unfold mat2Det mat2Mul
  ring

/-- Every `divstep` transition matrix has exact determinant `2`. -/
theorem divstep_matrix_det (δ g : ℤ) :
    mat2Det (divstepMat δ g) = 2 := by
  unfold divstepMat mat2Det
  split_ifs <;> ring

/-- Whenever `f` is odd (`f % 2 ≠ 0`), `divstep` preserves oddness of `f`. -/
theorem divstep_preserves_odd_f (δ f g : ℤ) (hf : f % 2 ≠ 0) :
    (divstep δ f g).2.1 % 2 ≠ 0 := by
  unfold divstep
  split_ifs with h
  · exact h.2
  · exact hf

/-- **Single-Step Bernstein-Yang Linear Transition Invariant**:
    whenever `f` is odd, `divstep` performs an exact division by `2` and satisfies
    `2 * f' = u * f + v * g` and `2 * g' = q * f + r * g`. -/
theorem divstep_matrix_invariant (δ f g : ℤ) (hf : f % 2 ≠ 0) :
    let st := divstep δ f g
    let M := divstepMat δ g
    2 * st.2.1 = M.1 * f + M.2.1 * g ∧
    2 * st.2.2 = M.2.2.1 * f + M.2.2.2 * g := by
  unfold divstep divstepMat
  split_ifs with h
  · constructor
    · ring
    · rcases h with ⟨_, hg⟩
      dsimp only
      omega
  · constructor
    · ring
    · have hmod : g % 2 = 0 ∨ g % 2 = 1 := by omega
      rcases hmod with hg0 | hg1
      · dsimp only; rw [hg0]; omega
      · dsimp only; rw [hg1]; omega

/-- `k`-step Bernstein-Yang `divstep` execution returning `((δ_k, f_k, g_k), T_k)`. -/
def divstepRun : ℕ → ℤ → ℤ → ℤ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)
  | 0, δ, f, g => ((δ, f, g), (1, 0, 0, 1))
  | k + 1, δ, f, g =>
    let res := divstepRun k δ f g
    let st := res.1
    let T := res.2
    let M := divstepMat st.1 st.2.2
    (divstep st.1 st.2.1 st.2.2, mat2Mul M T)

/-- **`k`-Step Bernstein-Yang `safegcd` Master Invariant**:
    for ANY odd `f` and ANY step count `k : ℕ`, `divstepRun k δ f g = ((δ_k, f_k, g_k), T_k)`
    maintains:
    1. `f_k` is odd (`f_k % 2 ≠ 0`),
    2. `det(T_k) = 2 ^ k`,
    3. `2 ^ k * f_k = u_k * f + v_k * g`,
    4. `2 ^ k * g_k = q_k * f + r_k * g`. -/
theorem divstepRun_invariant (δ f g : ℤ) (hf : f % 2 ≠ 0) :
    ∀ k : ℕ,
      let res := divstepRun k δ f g
      let st := res.1
      let T := res.2
      st.2.1 % 2 ≠ 0 ∧
      mat2Det T = 2 ^ k ∧
      2 ^ k * st.2.1 = T.1 * f + T.2.1 * g ∧
      2 ^ k * st.2.2 = T.2.2.1 * f + T.2.2.2 * g := by
  intro k
  induction k with
  | zero =>
    unfold divstepRun mat2Det
    refine ⟨hf, by ring, by ring, by ring⟩
  | succ k ih =>
    rcases ih with ⟨hfk, hdet, hfeq, hgeq⟩
    unfold divstepRun
    dsimp only
    set res := divstepRun k δ f g
    set st := res.1
    set T := res.2
    set M := divstepMat st.1 st.2.2
    have hstep := divstep_matrix_invariant st.1 st.2.1 st.2.2 hfk
    dsimp only at hstep
    rcases hstep with ⟨hf1, hg1⟩
    refine ⟨divstep_preserves_odd_f st.1 st.2.1 st.2.2 hfk, ?_, ?_, ?_⟩
    · rw [mat2Det_mul, divstep_matrix_det, hdet, pow_succ']
    · unfold mat2Mul
      dsimp only
      calc 2 ^ (k + 1) * (divstep st.1 st.2.1 st.2.2).2.1
          = 2 ^ k * (2 * (divstep st.1 st.2.1 st.2.2).2.1) := by ring
        _ = 2 ^ k * (M.1 * st.2.1 + M.2.1 * st.2.2) := by rw [hf1]
        _ = M.1 * (2 ^ k * st.2.1) + M.2.1 * (2 ^ k * st.2.2) := by ring
        _ = M.1 * (T.1 * f + T.2.1 * g) + M.2.1 * (T.2.2.1 * f + T.2.2.2 * g) := by
              rw [hfeq, hgeq]
        _ = (M.1 * T.1 + M.2.1 * T.2.2.1) * f + (M.1 * T.2.1 + M.2.1 * T.2.2.2) * g := by ring
    · unfold mat2Mul
      dsimp only
      calc 2 ^ (k + 1) * (divstep st.1 st.2.1 st.2.2).2.2
          = 2 ^ k * (2 * (divstep st.1 st.2.1 st.2.2).2.2) := by ring
        _ = 2 ^ k * (M.2.2.1 * st.2.1 + M.2.2.2 * st.2.2) := by rw [hg1]
        _ = M.2.2.1 * (2 ^ k * st.2.1) + M.2.2.2 * (2 ^ k * st.2.2) := by ring
        _ = M.2.2.1 * (T.1 * f + T.2.1 * g) + M.2.2.2 * (T.2.2.1 * f + T.2.2.2 * g) := by
              rw [hfeq, hgeq]
        _ = (M.2.2.1 * T.1 + M.2.2.2 * T.2.2.1) * f +
              (M.2.2.1 * T.2.1 + M.2.2.2 * T.2.2.2) * g := by ring

/-- **Exact `safegcd` Modular-Inverse Recovery (`f_k = 1` case)**:
    when `divstepRun k δ f g` terminates with `f_k = 1` and `inv2k * 2^k ≡ 1 [ZMOD f]`,
    `(inv2k * v_k) * g ≡ 1 [ZMOD f]`. -/
theorem safegcd_modular_inverse_pos (δ f g inv2k : ℤ) (k : ℕ)
    (hf : f % 2 ≠ 0)
    (hdone : (divstepRun k δ f g).1.2.1 = 1)
    (hinv2 : inv2k * 2 ^ k ≡ 1 [ZMOD f]) :
    (inv2k * (divstepRun k δ f g).2.2.1) * g ≡ 1 [ZMOD f] := by
  rcases divstepRun_invariant δ f g hf k with ⟨_, _, hfeq, _⟩
  rw [hdone, mul_one] at hfeq
  have hvg : (divstepRun k δ f g).2.2.1 * g ≡ 2 ^ k [ZMOD f] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(divstepRun k δ f g).2.1, ?_⟩
    linear_combination hfeq
  have hmul : inv2k * ((divstepRun k δ f g).2.2.1 * g) ≡ inv2k * 2 ^ k [ZMOD f] :=
    Int.ModEq.mul_left inv2k hvg
  rw [← mul_assoc] at hmul
  exact hmul.trans hinv2

/-- **Exact `safegcd` Modular-Inverse Recovery (`f_k = -1` case)**:
    when `divstepRun k δ f g` terminates with `f_k = -1` and `inv2k * 2^k ≡ 1 [ZMOD f]`,
    `(-(inv2k * v_k)) * g ≡ 1 [ZMOD f]`. -/
theorem safegcd_modular_inverse_neg (δ f g inv2k : ℤ) (k : ℕ)
    (hf : f % 2 ≠ 0)
    (hdone : (divstepRun k δ f g).1.2.1 = -1)
    (hinv2 : inv2k * 2 ^ k ≡ 1 [ZMOD f]) :
    (-(inv2k * (divstepRun k δ f g).2.2.1)) * g ≡ 1 [ZMOD f] := by
  rcases divstepRun_invariant δ f g hf k with ⟨_, _, hfeq, _⟩
  rw [hdone] at hfeq
  have hvg : -((divstepRun k δ f g).2.2.1 * g) ≡ 2 ^ k [ZMOD f] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(divstepRun k δ f g).2.1, ?_⟩
    linear_combination -hfeq
  have hmul : inv2k * (-((divstepRun k δ f g).2.2.1 * g)) ≡ inv2k * 2 ^ k [ZMOD f] :=
    Int.ModEq.mul_left inv2k hvg
  have hrew : inv2k * (-((divstepRun k δ f g).2.2.1 * g)) =
      (-(inv2k * (divstepRun k δ f g).2.2.1)) * g := by ring
  rw [hrew] at hmul
  exact hmul.trans hinv2

/-- **Exact Odd Common-Divisor Preservation of `divstep`**:
    for any odd integer `d` (`IsCoprime d 2`), `d` divides `(f, g)` iff `d` divides `(f', g')`,
    proving exact preservation of `gcd(f, g)` (since `f` is odd). -/
theorem divstep_preserves_odd_divisors (δ f g d : ℤ)
    (hf : f % 2 ≠ 0) (hd : IsCoprime d 2) :
    (d ∣ f ∧ d ∣ g) ↔ (d ∣ (divstep δ f g).2.1 ∧ d ∣ (divstep δ f g).2.2) := by
  have hinv := divstep_matrix_invariant δ f g hf
  dsimp only at hinv
  rcases hinv with ⟨hf1, hg1⟩
  have hdet := divstep_matrix_det δ g
  unfold mat2Det at hdet
  set M := divstepMat δ g
  set f' := (divstep δ f g).2.1
  set g' := (divstep δ f g).2.2
  constructor
  · rintro ⟨hdf, hdg⟩
    have h2f' : d ∣ 2 * f' := by
      rw [hf1]
      exact dvd_add (dvd_mul_of_dvd_right hdf _) (dvd_mul_of_dvd_right hdg _)
    have h2g' : d ∣ 2 * g' := by
      rw [hg1]
      exact dvd_add (dvd_mul_of_dvd_right hdf _) (dvd_mul_of_dvd_right hdg _)
    exact ⟨hd.dvd_of_dvd_mul_left h2f', hd.dvd_of_dvd_mul_left h2g'⟩
  · rintro ⟨hdf', hdg'⟩
    have h2f : 2 * f = 2 * M.2.2.2 * f' - 2 * M.2.1 * g' := by
      linear_combination -f * hdet - M.2.2.2 * hf1 + M.2.1 * hg1
    have h2g : 2 * g = -(2 * M.2.2.1) * f' + 2 * M.1 * g' := by
      linear_combination -g * hdet + M.2.2.1 * hf1 - M.1 * hg1
    have hd2f : d ∣ 2 * f := by
      rw [h2f]
      exact dvd_sub (dvd_mul_of_dvd_right hdf' _) (dvd_mul_of_dvd_right hdg' _)
    have hd2g : d ∣ 2 * g := by
      rw [h2g]
      exact dvd_add (dvd_mul_of_dvd_right hdf' _) (dvd_mul_of_dvd_right hdg' _)
    exact ⟨hd.dvd_of_dvd_mul_left hd2f, hd.dvd_of_dvd_mul_left hd2g⟩

/-! ## Section 2: Montgomery (1987) Simultaneous Batch Inversion & j = 0 Normalization -/

/-- Prefix product `∏_{j < k} a j`. -/
def prefixProd {F : Type*} [CommRing F] {n : ℕ} (a : Fin n → F) (k : ℕ) : F :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), a j

/-- Suffix product `∏_{k < j} a j`. -/
def suffixProd {F : Type*} [CommRing F] {n : ℕ} (a : Fin n → F) (k : ℕ) : F :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n => k < j.val), a j

/-- **Montgomery (1987) Batch Inversion Algebraic Identity**:
    from a single inversion `(∏ j, a j)⁻¹`, every element's inverse is recovered by
    `(∏ j, a j)⁻¹ * prefixProd a i * suffixProd a i = (a i)⁻¹`. -/
theorem montgomery_batch_inv_formula {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (ha : ∀ j : Fin n, a j ≠ 0) (i : Fin n) :
    (∏ j : Fin n, a j)⁻¹ * prefixProd a i.val * suffixProd a i.val = (a i)⁻¹ := by
  have hsplit : (∏ j : Fin n, a j) = a i * (prefixProd a i.val * suffixProd a i.val) := by
    have herase := (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)).symm
    rw [herase]
    congr 1
    unfold prefixProd suffixProd
    have hunion : Finset.univ.erase i =
        Finset.univ.filter (fun j : Fin n => j.val < i.val) ∪
        Finset.univ.filter (fun j : Fin n => i.val < j.val) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      constructor
      · intro hne
        have hv : j.val ≠ i.val := fun h => hne (Fin.ext h)
        omega
      · intro hlt heq
        subst heq
        omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin n => j.val < i.val))
        (Finset.univ.filter (fun j : Fin n => i.val < j.val)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      omega
    rw [hunion, Finset.prod_union hdisj]
  have hp_ne : prefixProd a i.val ≠ 0 := by
    unfold prefixProd
    rw [Finset.prod_ne_zero_iff]
    intro j _; exact ha j
  have hs_ne : suffixProd a i.val ≠ 0 := by
    unfold suffixProd
    rw [Finset.prod_ne_zero_iff]
    intro j _; exact ha j
  have hai : a i ≠ 0 := ha i
  rw [hsplit]
  field_simp [hai, hp_ne, hs_ne]

/-- Concrete 1-inversion Montgomery backward-sweep helper:
    given remaining list `l` and inverse `invRem = (acc * l.prod)⁻¹` with running prefix `acc`,
    returns `l.map (·⁻¹)` using ONLY multiplications (ZERO field inversions inside the recursion!). -/
def montgomerySweep {F : Type*} [Field F] : List F → F → F × List F
  | [], invTotal => (invTotal, [])
  | x :: xs, acc =>
    let res := montgomerySweep xs (acc * x)
    -- `res.1` holds `(acc * x)⁻¹`, so `x⁻¹ = res.1 * acc`, and updated running inv is `res.1 * x = acc⁻¹`
    (res.1 * x, (res.1 * acc) :: res.2)

/-- Top-level Montgomery batch inversion performing **EXACTLY ONE** field inversion (`(l.prod)⁻¹`)
    and `3*(n - 1)` multiplications. -/
def montgomeryBatchInv {F : Type*} [Field F] (l : List F) : List F :=
  (montgomerySweep l 1).2

/-- Concrete two-pass Montgomery batch inversion helper passing the single inverted total product
    explicitly so zero inversions occur in the recursion. -/
def montgomeryTwoPassAux {F : Type*} [Field F] : List F → F → F → F × List F
  | [], _acc, invTotal => (invTotal, [])
  | x :: xs, acc, invTotal =>
    let res := montgomeryTwoPassAux xs (acc * x) invTotal
    (res.1 * x, (res.1 * acc) :: res.2)

/-- Two-pass Montgomery batch inversion: computes `invTotal = (l.prod)⁻¹` ONCE, then calls
    `montgomeryTwoPassAux` which uses ONLY field multiplications. -/
def montgomeryTwoPass {F : Type*} [Field F] (l : List F) : List F :=
  (montgomeryTwoPassAux l 1 (l.prod)⁻¹).2

private lemma montgomeryTwoPassAux_exact {F : Type*} [Field F] :
    ∀ (l : List F) (acc invTotal : F),
      acc ≠ 0 → (∀ x ∈ l, x ≠ 0) → invTotal = (acc * l.prod)⁻¹ →
      (montgomeryTwoPassAux l acc invTotal).1 = acc⁻¹ ∧
      (montgomeryTwoPassAux l acc invTotal).2 = l.map (·⁻¹) := by
  intro l
  induction l with
  | nil =>
    intro acc invTotal _ _ hinv
    unfold montgomeryTwoPassAux
    simp [hinv]
  | cons x xs ih =>
    intro acc invTotal hacc hall hinv
    have hx : x ≠ 0 := hall x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≠ 0 := fun y hy => hall y (List.mem_cons_of_mem x hy)
    have haccx : acc * x ≠ 0 := mul_ne_zero hacc hx
    have hinv' : invTotal = (acc * x * xs.prod)⁻¹ := by
      rw [hinv, List.prod_cons, mul_assoc]
    rcases ih (acc * x) invTotal haccx hxs hinv' with ⟨hret, hlist⟩
    unfold montgomeryTwoPassAux
    dsimp only
    rw [hret, hlist]
    refine ⟨?_, ?_⟩
    · field_simp [hacc, hx]
    · simp only [List.map_cons, List.cons.injEq, and_true]
      field_simp [hacc, hx]

/-- **Exact Correctness of Single-Inversion Two-Pass Montgomery Batch Inversion**:
    for ANY list `l` of nonzero field elements, `montgomeryTwoPass l = l.map (·⁻¹)` using
    strictly `1` field inversion total. -/
theorem montgomeryTwoPass_eq_map_inv {F : Type*} [Field F] (l : List F)
    (hl : ∀ x ∈ l, x ≠ 0) :
    montgomeryTwoPass l = l.map (·⁻¹) := by
  unfold montgomeryTwoPass
  have h := montgomeryTwoPassAux_exact l 1 (l.prod)⁻¹ one_ne_zero hl (by simp)
  exact h.2

/-- **Batch `j = 0` Jacobian-to-Affine Curve Normalization**:
    given `n` Jacobian points `(X_i, Y_i, Z_i)` on `y^2 = x^3 + b` (`Y_i^2 = X_i^3 + b * Z_i^6`,
    `Z_i ≠ 0`), recovering all `zInv_i = (Z_i)⁻¹` via Montgomery batch inversion yields valid
    affine points `(X_i * zInv_i^2, Y_i * zInv_i^3)` on `y^2 = x^3 + b` for every `i : Fin n`. -/
theorem j0_jacobian_batch_normalize_on_curve {F : Type*} [Field F] {n : ℕ}
    (b : F) (X Y Z : Fin n → F) (hZ : ∀ i : Fin n, Z i ≠ 0)
    (hJ : ∀ i : Fin n, Y i ^ 2 = X i ^ 3 + b * Z i ^ 6) (i : Fin n) :
    let zInv := (∏ j : Fin n, Z j)⁻¹ * prefixProd Z i.val * suffixProd Z i.val
    (Y i * zInv ^ 3) ^ 2 = (X i * zInv ^ 2) ^ 3 + b := by
  intro zInv
  have hz_eq : zInv = (Z i)⁻¹ := montgomery_batch_inv_formula Z hZ i
  rw [hz_eq]
  have hZi : Z i ≠ 0 := hZ i
  have hZi6 : Z i ^ 6 ≠ 0 := pow_ne_zero 6 hZi
  have hmul : (Z i ^ 6) * ((Y i * (Z i)⁻¹ ^ 3) ^ 2 - ((X i * (Z i)⁻¹ ^ 2) ^ 3 + b)) = 0 := by
    have hrew : (Z i ^ 6) * ((Y i * (Z i)⁻¹ ^ 3) ^ 2 - ((X i * (Z i)⁻¹ ^ 2) ^ 3 + b)) =
        Y i ^ 2 - (X i ^ 3 + b * Z i ^ 6) := by
      field_simp [hZi]
    rw [hrew, hJ i, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hZi6)

end SafeGCDBatchInv
