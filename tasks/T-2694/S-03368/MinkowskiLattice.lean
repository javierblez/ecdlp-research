import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Blichfeldt (1914) Finite-Lattice Pigeonhole & Minkowski (1896)
# Shortest-Vector Bounds `λ₁(L) ≤ √d * |det(L)|^(1/d)`

Standalone Lean 4 + Mathlib formalization for T-2694 (D-06), building on
S-00805 (T-0799, GLV Babai rounding bounds) and S-03345 (T-2665,
Howgrave-Graham modular small-root lifting).

Formalizes:
1. **Discrete Siegel / Blichfeldt finite-box pigeonhole**:
   - Exact row-norm version: for `A : Fin m → Fin d → ℤ` and `B : ℕ`, if
     `∏ i, (2 * B * (∑ j, (A i j).natAbs) + 1) < (2 * B + 1) ^ d`, then there
     exists `x : Fin d → ℤ` with `x ≠ 0`, `∀ j, |x j| ≤ 2 * B`, and `∀ i, ∑ j, A i j * x j = 0`.
   - Entry-bound corollary (dense): if `∀ i j, |A i j| ≤ M` and
     `(2 * d * B * M + 1) ^ m < (2 * B + 1) ^ d`, the same conclusion holds.
   - Row-sparsity corollary: if `∀ i, ∑ j, (A i j).natAbs ≤ m * M` and
     `(2 * m * B * M + 1) ^ m < (2 * B + 1) ^ d`, the same conclusion holds.
2. **Minkowski convex-body theorem for full-rank real lattices (`Fin d → ℝ`)**:
   - Strict open-box theorem: for any invertible matrix `B : Matrix (Fin d) (Fin d) ℝ`
     and half-widths `R : Fin d → ℝ` with `∀ i, 0 < R i` and `|B.det| < ∏ i, R i`,
     there exists `z : Fin d → ℤ` with `z ≠ 0` and `∀ i, |(B.mulVec (fun j => (z j : ℝ))) i| < R i`.
   - Closed-box theorem via finite-lattice compactness: if `|B.det| ≤ ∏ i, R i` (`∀ i, 0 < R i`),
     there exists `z : Fin d → ℤ` with `z ≠ 0` and `∀ i, |(B.mulVec (fun j => (z j : ℝ))) i| ≤ R i`.
3. **Hypercube & Euclidean shortest-vector bounds**:
   - `minkowski_hypercube_inf`: for `d ≥ 1` and `B.det ≠ 0`, there exists nonzero `z : Fin d → ℤ`
     such that `∀ i, |v i| ≤ |B.det| ^ (1 / (d : ℝ))`.
   - `minkowski_euclidean_svp`: `√(∑ i, (v i)²) ≤ √d * |B.det| ^ (1 / (d : ℝ))`.
   - `minkowski_glv_2d` and `kernel_lattice_2d_det`: for the 2D GLV kernel lattice
     `B = ![![r, lam], ![0, 1]]` (`det = r > 0`), there exists a nonzero vector
     `(v₀, v₁) ∈ ℤ²` with `v₀ ≡ lam * v₁ (mod r)`, `|v_i| ≤ √r`, and `√(v₀² + v₁²) ≤ √2 * √r`.

Strictly uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
No `o(√r)` or wall-clock claims are made.
-/

namespace MinkowskiLattice

open Finset BigOperators

/-! ## Part 1: Discrete Siegel / Blichfeldt finite-box pigeonhole -/

section DiscreteSiegel

/-- Exact row-norm Siegel/Blichfeldt finite-box pigeonhole lemma:
    if `∏ i, (2 * B * (∑ j, |A i j|) + 1) < (2 * B + 1) ^ d`, then `A * x = 0`
    has a nonzero integer solution with `‖x‖_∞ ≤ 2 * B`. -/
theorem siegel_pigeonhole_row_norm {m d : ℕ} (A : Fin m → Fin d → ℤ) (B : ℕ)
    (hcard : ∏ i : Fin m, (2 * B * (∑ j : Fin d, (A i j).natAbs) + 1) < (2 * B + 1) ^ d) :
    ∃ x : Fin d → ℤ, x ≠ 0 ∧ (∀ j : Fin d, |x j| ≤ (2 * B : ℤ)) ∧
      (∀ i : Fin m, ∑ j : Fin d, A i j * x j = 0) := by
  let S : Fin m → ℕ := fun i => ∑ j : Fin d, (A i j).natAbs
  let Dom := Fin d → Fin (2 * B + 1)
  let Cod := ∀ i : Fin m, Fin (2 * B * S i + 1)
  let shift : Dom → Fin d → ℤ := fun u j => (u j : ℤ) - (B : ℤ)
  have hshift_bd : ∀ (u : Dom) (j : Fin d), |shift u j| ≤ (B : ℤ) := by
    intro u j
    dsimp [shift]
    have hlt : (u j : ℕ) < 2 * B + 1 := (u j).isLt
    rw [abs_le]
    constructor <;> omega
  have hrow_bd : ∀ (u : Dom) (i : Fin m),
      |(∑ j : Fin d, A i j * shift u j)| ≤ (B * S i : ℕ) := by
    intro u i
    calc
      |∑ j : Fin d, A i j * shift u j|
        ≤ ∑ j : Fin d, |A i j * shift u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |(A i j)| * |shift u j| := by
          refine Finset.sum_congr rfl ?_
          intro j _; exact abs_mul _ _
      _ ≤ ∑ j : Fin d, |(A i j)| * (B : ℤ) := by
          refine Finset.sum_le_sum ?_
          intro j _
          exact mul_le_mul_of_nonneg_left (hshift_bd u j) (abs_nonneg _)
      _ = (∑ j : Fin d, ((A i j).natAbs : ℤ)) * (B : ℤ) := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro j _; exact Int.abs_eq_natAbs _
      _ = ((B * S i : ℕ) : ℤ) := by
          dsimp [S]
          push_cast
          ring
  let f : Dom → Cod := fun u i =>
    let val : ℤ := ∑ j : Fin d, A i j * shift u j + (B * S i : ℕ)
    ⟨val.toNat, by
      have hbd := abs_le.mp (hrow_bd u i)
      push_cast at hbd
      have hnn : 0 ≤ val := by dsimp [val]; linarith
      have hle : val ≤ ((2 * B * S i : ℕ) : ℤ) := by
        dsimp [val]; linarith
      have hnat : val.toNat ≤ 2 * B * S i := by
        have hcast : (val.toNat : ℤ) = val := Int.toNat_of_nonneg hnn
        exact_mod_cast (hcast.symm ▸ hle)
      omega⟩
  have hcard_lt : Fintype.card Cod < Fintype.card Dom := by
    have hdom : Fintype.card Dom = (2 * B + 1) ^ d := by simp [Dom]
    have hcod : Fintype.card Cod = ∏ i : Fin m, (2 * B * S i + 1) := by simp [Cod]
    rw [hdom, hcod]
    exact hcard
  obtain ⟨u, v, huv_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  let x : Fin d → ℤ := fun j => shift u j - shift v j
  refine ⟨x, ?_, ?_, ?_⟩
  · intro hx0
    apply huv_ne
    funext j
    have hxj : (u j : ℤ) - (B : ℤ) - ((v j : ℤ) - (B : ℤ)) = 0 := congrFun hx0 j
    apply Fin.ext
    omega
  · intro j
    have hu := hshift_bd u j
    have hv := hshift_bd v j
    dsimp [x]
    calc
      |shift u j - shift v j| ≤ |shift u j| + |shift v j| := abs_sub _ _
      _ ≤ (B : ℤ) + (B : ℤ) := add_le_add hu hv
      _ = (2 * B : ℤ) := by ring
  · intro i
    have hfi : (f u i).val = (f v i).val := congrArg Fin.val (congrFun hf_eq i)
    have hbu := abs_le.mp (hrow_bd u i)
    have hbv := abs_le.mp (hrow_bd v i)
    have hsum_eq : ∑ j : Fin d, A i j * shift u j = ∑ j : Fin d, A i j * shift v j := by
      dsimp [f] at hfi
      omega
    calc
      ∑ j : Fin d, A i j * x j
        = ∑ j : Fin d, (A i j * shift u j - A i j * shift v j) := by
          refine Finset.sum_congr rfl ?_
          intro j _; dsimp [x]; ring
      _ = (∑ j : Fin d, A i j * shift u j) - (∑ j : Fin d, A i j * shift v j) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hsum_eq

/-- Dense entry-bound Siegel/Blichfeldt corollary: if `∀ i j, |A i j| ≤ M` and
    `(2 * d * B * M + 1) ^ m < (2 * B + 1) ^ d`, there exists a nonzero kernel
    vector `x` with `‖x‖_∞ ≤ 2 * B`. -/
theorem siegel_pigeonhole_entry_bound {m d : ℕ} (A : Fin m → Fin d → ℤ) (B M : ℕ)
    (hM : ∀ (i : Fin m) (j : Fin d), |A i j| ≤ (M : ℤ))
    (hcard : (2 * d * B * M + 1) ^ m < (2 * B + 1) ^ d) :
    ∃ x : Fin d → ℤ, x ≠ 0 ∧ (∀ j : Fin d, |x j| ≤ (2 * B : ℤ)) ∧
      (∀ i : Fin m, ∑ j : Fin d, A i j * x j = 0) := by
  refine siegel_pigeonhole_row_norm A B ?_
  have hprod_le : ∏ i : Fin m, (2 * B * (∑ j : Fin d, (A i j).natAbs) + 1) ≤
      (2 * d * B * M + 1) ^ m := by
    calc
      ∏ i : Fin m, (2 * B * (∑ j : Fin d, (A i j).natAbs) + 1)
        ≤ ∏ _i : Fin m, (2 * d * B * M + 1) := by
          have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              2 * B * (∑ j : Fin d, (A i j).natAbs) + 1 ≤ 2 * d * B * M + 1 := by
            intro i _
            have hsum_le : ∑ j : Fin d, (A i j).natAbs ≤ d * M := by
              calc
                ∑ j : Fin d, (A i j).natAbs
                  ≤ ∑ _j : Fin d, M := by
                    refine Finset.sum_le_sum ?_
                    intro j _
                    have h := hM i j
                    have hnat : ((A i j).natAbs : ℤ) ≤ (M : ℤ) := by
                      rw [← Int.abs_eq_natAbs]; exact h
                    exact_mod_cast hnat
                _ = d * M := by simp
            have hmul : 2 * B * (∑ j : Fin d, (A i j).natAbs) ≤ 2 * d * B * M := by
              calc 2 * B * (∑ j : Fin d, (A i j).natAbs)
                  ≤ 2 * B * (d * M) := Nat.mul_le_mul_left _ hsum_le
                _ = 2 * d * B * M := by ring
            exact Nat.add_le_add_right hmul 1
          exact Finset.prod_le_prod hle
      _ = (2 * d * B * M + 1) ^ m := by simp
  exact lt_of_le_of_lt hprod_le hcard

/-- Sparse-row Siegel/Blichfeldt corollary matching `(2 * m * B * M + 1) ^ m < (2 * B + 1) ^ d`
    whenever each row has `ℓ₁`-norm at most `m * M`. -/
theorem siegel_pigeonhole_sparse_row {m d : ℕ} (A : Fin m → Fin d → ℤ) (B M : ℕ)
    (hrow : ∀ i : Fin m, ∑ j : Fin d, (A i j).natAbs ≤ m * M)
    (hcard : (2 * m * B * M + 1) ^ m < (2 * B + 1) ^ d) :
    ∃ x : Fin d → ℤ, x ≠ 0 ∧ (∀ j : Fin d, |x j| ≤ (2 * B : ℤ)) ∧
      (∀ i : Fin m, ∑ j : Fin d, A i j * x j = 0) := by
  refine siegel_pigeonhole_row_norm A B ?_
  have hprod_le : ∏ i : Fin m, (2 * B * (∑ j : Fin d, (A i j).natAbs) + 1) ≤
      (2 * m * B * M + 1) ^ m := by
    calc
      ∏ i : Fin m, (2 * B * (∑ j : Fin d, (A i j).natAbs) + 1)
        ≤ ∏ _i : Fin m, (2 * m * B * M + 1) := by
          have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              2 * B * (∑ j : Fin d, (A i j).natAbs) + 1 ≤ 2 * m * B * M + 1 := by
            intro i _
            have hr := hrow i
            have hmul : 2 * B * (∑ j : Fin d, (A i j).natAbs) ≤ 2 * m * B * M := by
              calc 2 * B * (∑ j : Fin d, (A i j).natAbs)
                  ≤ 2 * B * (m * M) := Nat.mul_le_mul_left _ hr
                _ = 2 * m * B * M := by ring
            exact Nat.add_le_add_right hmul 1
          exact Finset.prod_le_prod hle
      _ = (2 * m * B * M + 1) ^ m := by simp
  exact lt_of_le_of_lt hprod_le hcard

end DiscreteSiegel

/-! ## Part 2: Minkowski convex-body theorem for full-rank real lattices -/

section MinkowskiBox

open MeasureTheory

/-- Strict open-box Minkowski theorem for a full-rank real lattice `L = B(ℤ^d)`:
    if `∀ i, 0 < R i` and `|B.det| < ∏ i, R i`, there exists nonzero `z : Fin d → ℤ`
    such that `∀ i, |(B.mulVec (fun j => (z j : ℝ))) i| < R i`. -/
theorem minkowski_open_box {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    (R : Fin d → ℝ) (hR : ∀ i : Fin d, 0 < R i)
    (hvol : |B.det| < ∏ i : Fin d, R i) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      ∀ i : Fin d, |(B.mulVec (fun j => (z j : ℝ))) i| < R i := by
  have hdet_u : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  let s_out : Set (Fin d → ℝ) := Set.pi Set.univ (fun i => Set.Ioo (-(R i)) (R i))
  let s : Set (Fin d → ℝ) := (Matrix.toLin' B) ⁻¹' s_out
  -- Symmetry: `v ∈ s → -v ∈ s`
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx i _
    have hxi : ((Matrix.toLin' B) x) i ∈ Set.Ioo (-(R i)) (R i) := hx i (Set.mem_univ i)
    have hneg : ((Matrix.toLin' B) (-x)) i = -(((Matrix.toLin' B) x) i) := by
      simp [map_neg]
    rw [hneg]
    exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
  -- Convexity
  have hconv : Convex ℝ s := by
    have hconv_out : Convex ℝ s_out :=
      convex_pi (fun i _ => convex_Ioo (-(R i)) (R i))
    exact hconv_out.linear_preimage (Matrix.toLin' B)
  -- Standard integer lattice `ℤ^d ⊂ ℝ^d` and fundamental domain `[0, 1)^d`
  let L : AddSubgroup (Fin d → ℝ) :=
    { carrier := {v | ∀ j : Fin d, ∃ z : ℤ, v j = (z : ℝ)}
      zero_mem' := fun _ => ⟨0, by simp⟩
      add_mem' := fun hx hy j => by
        obtain ⟨zx, hzx⟩ := hx j
        obtain ⟨zy, hzy⟩ := hy j
        exact ⟨zx + zy, by simp [hzx, hzy]⟩
      neg_mem' := fun hx j => by
        obtain ⟨zx, hzx⟩ := hx j
        exact ⟨-zx, by simp [hzx]⟩ }
  have : Countable ↥L := by
    have hinj : Function.Injective (fun v : ↥L => fun j : Fin d => (v.2 j).choose) := by
      intro u v huv
      apply Subtype.ext
      funext j
      have hc : (u.2 j).choose = (v.2 j).choose := congrFun huv j
      rw [(u.2 j).choose_spec, (v.2 j).choose_spec, hc]
    exact hinj.countable
  let F : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)
  have hF_fund : MeasureTheory.IsAddFundamentalDomain L F volume := by
    refine ⟨?_, ?_, ?_⟩
    · exact (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet
    · refine Filter.Eventually.of_forall (fun x => ?_)
      let g : Fin d → ℝ := fun j => -((Int.floor (x j) : ℤ) : ℝ)
      have hgL : g ∈ L := fun j => ⟨-Int.floor (x j), by dsimp [g]; push_cast; ring⟩
      refine ⟨⟨g, hgL⟩, ?_⟩
      intro j _
      change g j + x j ∈ Set.Ico (0 : ℝ) 1
      dsimp [g]
      have h1 : ((Int.floor (x j) : ℤ) : ℝ) ≤ x j := Int.floor_le (x j)
      have h2 : x j < ((Int.floor (x j) : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (x j)
      exact ⟨by linarith, by linarith⟩
    · intro g₁ g₂ hne
      refine Disjoint.aedisjoint ?_
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      rw [Set.mem_vadd_set] at hy₁ hy₂
      rcases hy₁ with ⟨w₁, hw₁, hw₁_eq⟩
      rcases hy₂ with ⟨w₂, hw₂, hw₂_eq⟩
      apply hne
      apply Subtype.ext
      funext j
      obtain ⟨z₁, hz₁⟩ := g₁.2 j
      obtain ⟨z₂, hz₂⟩ := g₂.2 j
      have hy1j : (z₁ : ℝ) + w₁ j = y j := by
        have h := congrFun hw₁_eq j
        change (g₁.1) j + w₁ j = y j at h
        rwa [hz₁] at h
      have hy2j : (z₂ : ℝ) + w₂ j = y j := by
        have h := congrFun hw₂_eq j
        change (g₂.1) j + w₂ j = y j at h
        rwa [hz₂] at h
      have hw1j := hw₁ j (Set.mem_univ j)
      have hw2j := hw₂ j (Set.mem_univ j)
      have hfl1 : Int.floor (y j) = z₁ :=
        Int.floor_eq_iff.mpr ⟨by linarith [hw1j.1], by linarith [hw1j.2]⟩
      have hfl2 : Int.floor (y j) = z₂ :=
        Int.floor_eq_iff.mpr ⟨by linarith [hw2j.1], by linarith [hw2j.2]⟩
      rw [hz₁, hz₂, ← hfl1, hfl2]
  -- Volume of `s_out` is `∏ i, (2 * R i) = 2 ^ d * ∏ i, R i`
  have hvol_out : volume s_out = ENNReal.ofReal (∏ i : Fin d, (2 * R i)) := by
    rw [Real.volume_pi_Ioo]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hR i])]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _; ring
  -- Change of variables: `volume (B⁻¹ s_out) = |det B⁻¹| * volume s_out = |det B|⁻¹ * volume s_out`
  have hvol_s : volume s = ENNReal.ofReal (|B.det|⁻¹ * ∏ i : Fin d, (2 * R i)) := by
    have himg : s = (Matrix.toLin' B⁻¹) '' s_out := by
      ext x
      simp only [s, Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        refine ⟨Matrix.toLin' B x, hx, ?_⟩
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.nonsing_inv_mul B hdet_u,
            Matrix.toLin'_one, LinearMap.id_apply]
      · rintro ⟨y, hy, rfl⟩
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.mul_nonsing_inv B hdet_u,
            Matrix.toLin'_one, LinearMap.id_apply]
        exact hy
    rw [himg, MeasureTheory.Measure.addHaar_image_linearMap volume (Matrix.toLin' B⁻¹) s_out]
    rw [LinearMap.det_toLin', Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, hvol_out]
    rw [← ENNReal.ofReal_mul (by positivity)]
  -- Volume of fundamental domain `F = [0, 1)^d` is `1`
  have hvol_F : volume F = 1 := by
    rw [Real.volume_pi_Ico]
    simp
  -- Check Minkowski volume inequality: `volume F * 2 ^ finrank ℝ (Fin d → ℝ) < volume s`
  have hineq : volume F * (2 : ENNReal) ^ Module.finrank ℝ (Fin d → ℝ) < volume s := by
    rw [Module.finrank_pi, Fintype.card_fin, hvol_F, one_mul, hvol_s]
    have hpow : (2 : ENNReal) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hpow]
    have hreal_lt : (2 : ℝ) ^ d < |B.det|⁻¹ * ∏ i : Fin d, (2 * R i) := by
      have hprod2 : ∏ i : Fin d, (2 * R i) = (2 : ℝ) ^ d * ∏ i : Fin d, R i := by
        rw [Finset.prod_mul_distrib]
        simp
      rw [hprod2]
      have hpos_det : 0 < |B.det| := abs_pos.mpr hdet
      have hratio : 1 < |B.det|⁻¹ * ∏ i : Fin d, R i := by
        rw [← div_eq_inv_mul, one_lt_div hpos_det]
        exact hvol
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      nlinarith
    exact ENNReal.ofReal_lt_ofReal_iff (by
      have hpos_det : 0 < |B.det| := abs_pos.mpr hdet
      have hpos_prod : 0 < ∏ i : Fin d, (2 * R i) := Finset.prod_pos (fun i _ => by linarith [hR i])
      positivity) |>.mpr hreal_lt
  -- Apply Mathlib's Minkowski convex-body theorem
  obtain ⟨⟨v, hvL⟩, hv_ne, hv_s⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hF_fund hsymm hconv hineq
  -- Extract integer coordinates `z : Fin d → ℤ` with `v j = (z j : ℝ)`
  let z : Fin d → ℤ := fun j => (hvL j).choose
  have hz : ∀ j : Fin d, v j = (z j : ℝ) := fun j => (hvL j).choose_spec
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hv_ne
    apply Subtype.ext
    funext j
    simp [hz j, hz0]
  refine ⟨z, hz_ne, ?_⟩
  intro i
  have hv_eq : (fun j : Fin d => (z j : ℝ)) = v := funext (fun j => (hz j).symm)
  rw [hv_eq]
  have hmem := hv_s i (Set.mem_univ i)
  have hlin : (Matrix.toLin' B v) i = (B.mulVec v) i := rfl
  rw [hlin] at hmem
  exact abs_lt.mpr hmem

/-- Closed-box Minkowski theorem for full-rank real lattices (`d ≥ 1`):
    if `∀ i, 0 < R i` and `|B.det| ≤ ∏ i, R i`, there exists nonzero `z : Fin d → ℤ`
    such that `∀ i, |(B.mulVec (fun j => (z j : ℝ))) i| ≤ R i`. -/
theorem minkowski_closed_box {d : ℕ} (hd : 1 ≤ d) (B : Matrix (Fin d) (Fin d) ℝ)
    (hdet : B.det ≠ 0) (R : Fin d → ℝ) (hR : ∀ i : Fin d, 0 < R i)
    (hvol : |B.det| ≤ ∏ i : Fin d, R i) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      ∀ i : Fin d, |(B.mulVec (fun j => (z j : ℝ))) i| ≤ R i := by
  -- For each `k : ℕ`, expand the box by factor `1 + 1 / (k + 1)`
  have hstep : ∀ k : ℕ, ∃ z : Fin d → ℤ, z ≠ 0 ∧
      ∀ i : Fin d, |(B.mulVec (fun j => (z j : ℝ))) i| <
        R i * (1 + (1 : ℝ) / ((k : ℝ) + 1)) := by
    intro k
    let Rk : Fin d → ℝ := fun i => R i * (1 + (1 : ℝ) / ((k : ℝ) + 1))
    have hRk_pos : ∀ i : Fin d, 0 < Rk i := fun i =>
      mul_pos (hR i) (by positivity)
    have hfac_gt : (1 : ℝ) < (1 + (1 : ℝ) / ((k : ℝ) + 1)) ^ d := by
      have hbase : (1 : ℝ) < 1 + (1 : ℝ) / ((k : ℝ) + 1) := by
        have : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
        linarith
      exact one_lt_pow₀ hbase (by omega)
    have hRk_vol : |B.det| < ∏ i : Fin d, Rk i := by
      have hprod_eq : ∏ i : Fin d, Rk i =
          (∏ i : Fin d, R i) * (1 + (1 : ℝ) / ((k : ℝ) + 1)) ^ d := by
        dsimp [Rk]
        rw [Finset.prod_mul_distrib]
        simp
      rw [hprod_eq]
      have hprod_pos : 0 < ∏ i : Fin d, R i := Finset.prod_pos (fun i _ => hR i)
      nlinarith
    exact minkowski_open_box B hdet Rk hRk_pos hRk_vol
  choose zs hzs_ne hzs_bd using hstep
  -- Uniform coordinate bound via `B⁻¹`
  let M : Fin d → ℤ := fun j =>
    (Nat.ceil (∑ i : Fin d, |B⁻¹ j i| * (2 * R i)) : ℤ)
  have hzs_mem : ∀ (k : ℕ) (j : Fin d), zs k j ∈ Finset.Icc (-(M j)) (M j) := by
    intro k j
    have hv_eq : (fun t : Fin d => (zs k t : ℝ)) =
        B⁻¹.mulVec (B.mulVec (fun t : Fin d => (zs k t : ℝ))) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]
    have hcoord : (zs k j : ℝ) =
        ∑ i : Fin d, B⁻¹ j i * (B.mulVec (fun t : Fin d => (zs k t : ℝ))) i := by
      have := congrFun hv_eq j
      simpa [Matrix.mulVec, dotProduct] using this
    have habs_real : |(zs k j : ℝ)| ≤ ∑ i : Fin d, |B⁻¹ j i| * (2 * R i) := by
      rw [hcoord]
      calc
        |∑ i : Fin d, B⁻¹ j i * (B.mulVec (fun t : Fin d => (zs k t : ℝ))) i|
          ≤ ∑ i : Fin d, |B⁻¹ j i * (B.mulVec (fun t : Fin d => (zs k t : ℝ))) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |B⁻¹ j i| * |(B.mulVec (fun t : Fin d => (zs k t : ℝ))) i| := by
            refine Finset.sum_congr rfl ?_
            intro i _; exact abs_mul _ _
        _ ≤ ∑ i : Fin d, |B⁻¹ j i| * (2 * R i) := by
            refine Finset.sum_le_sum ?_
            intro i _
            have hfac_le : 1 + (1 : ℝ) / ((k : ℝ) + 1) ≤ 2 := by
              have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
              linarith
            have hb_i : |(B.mulVec (fun t : Fin d => (zs k t : ℝ))) i| ≤ 2 * R i := by
              have hlt := hzs_bd k i
              have hRi := hR i
              nlinarith
            exact mul_le_mul_of_nonneg_left hb_i (abs_nonneg _)
    have hle_M : |(zs k j : ℝ)| ≤ (M j : ℝ) := by
      dsimp [M]
      exact habs_real.trans (Nat.le_ceil _)
    have hbounds := abs_le.mp hle_M
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast hbounds.1
    · exact_mod_cast hbounds.2
  -- Finite box contains infinitely many `k`, so some nonzero `z₀` repeats infinitely often
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun j => Finset.Icc (-(M j)) (M j))
  let g : ℕ → {z : Fin d → ℤ // z ∈ box} := fun k =>
    ⟨zs k, Fintype.mem_piFinset.mpr (hzs_mem k)⟩
  obtain ⟨⟨z₀, _⟩, hinf⟩ := Finite.exists_infinite_fiber g
  have hz₀_ne : z₀ ≠ 0 := by
    obtain ⟨k, hk⟩ := hinf.nonempty
    have hzk : zs k = z₀ := congrArg Subtype.val hk
    rw [← hzk]
    exact hzs_ne k
  refine ⟨z₀, hz₀_ne, ?_⟩
  intro i
  by_contra hgt
  push Not at hgt
  set ε : ℝ := |(B.mulVec (fun j => (z₀ j : ℝ))) i| - R i
  have hε_pos : 0 < ε := sub_pos.mpr hgt
  obtain ⟨K, hK⟩ := exists_nat_gt (R i / ε)
  obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt K
  have hzk : zs k = z₀ := congrArg Subtype.val hk_mem
  have hbd_k := hzs_bd k i
  rw [hzk] at hbd_k
  have hsmall : R i / ((k : ℝ) + 1) < ε := by
    have hk_real : R i / ε < (k : ℝ) + 1 := by
      have : (K : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hε_pos).mp hk_real
    linarith
  have heq_mul : R i * (1 + (1 : ℝ) / ((k : ℝ) + 1)) = R i + R i / ((k : ℝ) + 1) := by ring
  rw [heq_mul] at hbd_k
  dsimp [ε] at hsmall
  linarith

/-- **Minkowski hypercube bound**: for any full-rank real lattice `L = B(ℤ^d)` (`d ≥ 1`),
    there exists nonzero `z : Fin d → ℤ` with `∀ i, |(B*z) i| ≤ |det B|^(1/d)`. -/
theorem minkowski_hypercube_inf {d : ℕ} (hd : 1 ≤ d) (B : Matrix (Fin d) (Fin d) ℝ)
    (hdet : B.det ≠ 0) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      ∀ i : Fin d, |(B.mulVec (fun j => (z j : ℝ))) i| ≤ |B.det| ^ ((1 : ℝ) / (d : ℝ)) := by
  let r0 : ℝ := |B.det| ^ ((1 : ℝ) / (d : ℝ))
  have hdet_pos : 0 < |B.det| := abs_pos.mpr hdet
  have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos hdet_pos _
  have hprod : ∏ _i : Fin d, r0 = |B.det| := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    dsimp [r0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet_pos)]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hd_ne, Real.rpow_one]
  exact minkowski_closed_box hd B hdet (fun _ => r0) (fun _ => hr0_pos) hprod.symm.le

/-- **Minkowski Euclidean shortest-vector bound**:
    `∃ z ≠ 0, √(∑ i, ((B*z) i)²) ≤ √d * |det B|^(1/d)`. -/
theorem minkowski_euclidean_svp {d : ℕ} (hd : 1 ≤ d) (B : Matrix (Fin d) (Fin d) ℝ)
    (hdet : B.det ≠ 0) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      Real.sqrt (∑ i : Fin d, ((B.mulVec (fun j => (z j : ℝ))) i) ^ 2) ≤
        Real.sqrt (d : ℝ) * |B.det| ^ ((1 : ℝ) / (d : ℝ)) := by
  obtain ⟨z, hz_ne, hz_bd⟩ := minkowski_hypercube_inf hd B hdet
  refine ⟨z, hz_ne, ?_⟩
  set r0 : ℝ := |B.det| ^ ((1 : ℝ) / (d : ℝ))
  have hr0_nn : 0 ≤ r0 := Real.rpow_nonneg (abs_nonneg _) _
  have hsum_le : ∑ i : Fin d, ((B.mulVec (fun j => (z j : ℝ))) i) ^ 2 ≤
      (d : ℝ) * r0 ^ 2 := by
    calc
      ∑ i : Fin d, ((B.mulVec (fun j => (z j : ℝ))) i) ^ 2
        ≤ ∑ _i : Fin d, r0 ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro i _
          have hi := hz_bd i
          have hsq : |((B.mulVec (fun j => (z j : ℝ))) i)| ^ 2 ≤ r0 ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hi 2
          rwa [sq_abs] at hsq
      _ = (d : ℝ) * r0 ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin d, ((B.mulVec (fun j => (z j : ℝ))) i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * r0 ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt (d : ℝ) * Real.sqrt (r0 ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (d : ℝ) * r0 := by rw [Real.sqrt_sq hr0_nn]

/-- Determinant of the 2D modular / GLV kernel basis `[[M, a], [0, 1]]` equals `M`. -/
theorem kernel_lattice_2d_det (M a : ℝ) :
    (Matrix.of ![![M, a], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ).det = M := by
  simp [Matrix.det_fin_two]

/-- **2D GLV / modular congruence specialization**:
    for any modulus `M > 0` and integer residue `a : ℤ`, there exists a nonzero vector
    `(v₀, v₁) ∈ ℤ²` with `v₀ ≡ a * v₁ (mod M)`, `max(|v₀|, |v₁|) ≤ √M`, and
    `√(v₀² + v₁²) ≤ √2 * √M`. -/
theorem minkowski_glv_2d (M a : ℤ) (hM : 0 < M) :
    ∃ v₀ v₁ : ℤ, (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧
      (M ∣ (v₀ - a * v₁)) ∧
      |(v₀ : ℝ)| ≤ Real.sqrt (M : ℝ) ∧
      |(v₁ : ℝ)| ≤ Real.sqrt (M : ℝ) ∧
      Real.sqrt ((v₀ : ℝ) ^ 2 + (v₁ : ℝ) ^ 2) ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(M : ℝ), (a : ℝ)], ![0, 1]]
  have hdet_eq : B.det = (M : ℝ) := kernel_lattice_2d_det (M : ℝ) (a : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Int.cast_pos.mpr hM
  have hdet_ne : B.det ≠ 0 := by rw [hdet_eq]; exact ne_of_gt hM_pos
  have hsqrt_eq : |B.det| ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt (M : ℝ) := by
    rw [hdet_eq, abs_of_pos hM_pos]
    exact (Real.sqrt_eq_rpow (M : ℝ)).symm
  obtain ⟨z, hz_ne, hz_bd⟩ := minkowski_hypercube_inf (by omega : 1 ≤ 2) B hdet_ne
  let v₀ : ℤ := M * z 0 + a * z 1
  let v₁ : ℤ := z 1
  have hv0_real : (B.mulVec (fun j => (z j : ℝ))) 0 = (v₀ : ℝ) := by
    simp [B, v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv1_real : (B.mulVec (fun j => (z j : ℝ))) 1 = (v₁ : ℝ) := by
    simp [B, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbd0 : |(v₀ : ℝ)| ≤ Real.sqrt (M : ℝ) := by
    have := hz_bd 0
    rwa [hv0_real, hsqrt_eq] at this
  have hbd1 : |(v₁ : ℝ)| ≤ Real.sqrt (M : ℝ) := by
    have := hz_bd 1
    rwa [hv1_real, hsqrt_eq] at this
  have hne : v₀ ≠ 0 ∨ v₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hz_ne
    funext j
    fin_cases j
    · have : M * z 0 = 0 := by dsimp [v₀, v₁] at h; rw [h.2, mul_zero, add_zero] at h; exact h.1
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hM)
    · exact h.2
  have hdvd : M ∣ (v₀ - a * v₁) := ⟨z 0, by dsimp [v₀, v₁]; ring⟩
  have hl2 : Real.sqrt ((v₀ : ℝ) ^ 2 + (v₁ : ℝ) ^ 2) ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
    have h0sq : (v₀ : ℝ) ^ 2 ≤ (M : ℝ) := by
      have h := pow_le_pow_left₀ (abs_nonneg (v₀ : ℝ)) hbd0 2
      rwa [sq_abs, Real.sq_sqrt (le_of_lt hM_pos)] at h
    have h1sq : (v₁ : ℝ) ^ 2 ≤ (M : ℝ) := by
      have h := pow_le_pow_left₀ (abs_nonneg (v₁ : ℝ)) hbd1 2
      rwa [sq_abs, Real.sq_sqrt (le_of_lt hM_pos)] at h
    calc
      Real.sqrt ((v₀ : ℝ) ^ 2 + (v₁ : ℝ) ^ 2)
        ≤ Real.sqrt (2 * (M : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := Real.sqrt_mul (by norm_num) _
  exact ⟨v₀, v₁, hne, hdvd, hbd0, hbd1, hl2⟩

end MinkowskiBox

end MinkowskiLattice
