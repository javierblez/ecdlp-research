import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic

/-!
# Expander Mixing Lemma, Cheeger Spectral-Gap Inequality, & Cayley TV Mixing Bound

Standalone Lean 4 + Mathlib formalization for `T-2683` (`D-09`):
1. Finite Euclidean inner-product geometry on `Fin n → ℝ`:
   - Exact Lagrange / Cauchy-Schwarz identity `2 * (‖x‖₂² ‖y‖₂² - ⟨x, y⟩²) = ∑ i, ∑ j, (x i * y j - x j * y i)²`,
   - Cauchy-Schwarz `|⟨x, y⟩| ≤ ‖x‖₂ * ‖y‖₂`, `L_1`-to-`L_2` bridge `‖x‖₁ ≤ √n * ‖x‖₂`,
   - Total-variation bound `tvDist p q ≤ (1 / 2) * √n * ‖p - q‖₂`.
2. Indicator-vector orthogonal decomposition & Expander Mixing Lemma:
   - Exact decomposition `1_S = (|S| / n) * 1 + 1_S^⊥` with `⟨1, 1_S^⊥⟩ = 0` and
     `‖1_S^⊥‖₂² = |S| * (1 - |S| / n) ≤ |S|`,
   - For any linear `d`-regular operator `M` fixing `1` and `1^⊥` with spectral contraction
     `‖M v‖₂ ≤ λ * ‖v‖₂` on `1^⊥`:
     - Exact edge-discrepancy identity `e(S, T) - (d / n) * |S| * |T| = ⟨1_S^⊥, M 1_T^⊥⟩`,
     - Tight Expander Mixing Lemma `|e(S, T) - (d / n) * |S| * |T|| ≤ λ * √(|S|(1 - |S|/n) * |T|(1 - |T|/n))`,
     - Standard Expander Mixing Lemma `|e(S, T) - (d / n) * |S| * |T|| ≤ λ * √(|S| * |T|)`.
3. Exact Cheeger spectral-gap conductance lower bound:
   - `e(S, Sᶜ) ≥ (d - λ) * |S| * (1 - |S| / n)` for every `S ⊆ Fin n`,
   - `e(S, Sᶜ) / |S| ≥ (d - λ) / 2` for every nonempty cut `0 < |S| ≤ n / 2` (`λ ≤ d`).
4. Inductive `t`-step Markov / Cayley-walk total-variation mixing bound:
   - Exact variance identity `‖p - u‖₂² = ‖p‖₂² - 1 / n ≤ 1 - 1 / n ≤ 1` for every probability distribution `p`,
   - Inductive `t`-step spectral contraction `‖P^t v‖₂ ≤ λ^t * ‖v‖₂` on `1^⊥`,
   - Exact TV mixing bound `tvDist (P^t p) u ≤ (1 / 2) * √n * λ^t * ‖p - u‖₂ ≤ (1 / 2) * √n * λ^t`.
-/

namespace ExpanderMixingCheeger

open scoped BigOperators

/-! ## Part 1: Finite Euclidean Inner Product, Cauchy-Schwarz, & `L_1`-`L_2` Bridge -/

section EuclideanCore

/-- Standard inner product `⟨x, y⟩ = ∑ i, x i * y i` on `Fin n → ℝ`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm `‖x‖₂² = ⟨x, x⟩`. -/
def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  dot x x

/-- Euclidean `L_2` norm `‖x‖₂ = √(‖x‖₂²)`. -/
noncomputable def l2Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (normSq x)

/-- `L_1` norm `‖x‖₁ = ∑ i, |x i|`. -/
def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i|

/-- Total variation distance `tvDist p q = (1 / 2) * ∑ i, |p i - q i|`. -/
noncomputable def tvDist {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * l1Norm (p - q)

/-- Symmetry of `dot`. -/
theorem dot_comm {n : ℕ} (x y : Fin n → ℝ) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Left additivity of `dot`. -/
theorem dot_add_left {n : ℕ} (x y z : Fin n → ℝ) :
    dot (x + y) z = dot x z + dot y z := by
  unfold dot
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `dot`. -/
theorem dot_add_right {n : ℕ} (x y z : Fin n → ℝ) :
    dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y x, dot_comm z x]

/-- Right subtraction of `dot`. -/
theorem dot_sub_right {n : ℕ} (x y z : Fin n → ℝ) :
    dot x (y - z) = dot x y - dot x z := by
  unfold dot
  simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar linearity of `dot`. -/
theorem dot_smul_left {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    dot (c • x) y = c * dot x y := by
  unfold dot
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Right scalar linearity of `dot`. -/
theorem dot_smul_right {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

/-- `normSq x ≥ 0`. -/
theorem normSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- `l2Norm x ≥ 0`. -/
theorem l2Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

/-- `(l2Norm x)^2 = normSq x`. -/
theorem l2Norm_sq {n : ℕ} (x : Fin n → ℝ) : (l2Norm x) ^ 2 = normSq x :=
  Real.sq_sqrt (normSq_nonneg x)

/-- Exact Lagrange identity:
`2 * (‖x‖₂² * ‖y‖₂² - ⟨x, y⟩²) = ∑ i, ∑ j, (x i * y j - x j * y i)²`. -/
theorem lagrange_identity {n : ℕ} (x y : Fin n → ℝ) :
    2 * (normSq x * normSq y - (dot x y) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (x i * y j - x j * y i) ^ 2 := by
  have hexp :
      ∑ i : Fin n, ∑ j : Fin n, (x i * y j - x j * y i) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, (x i * x i) * (y j * y j))
        - 2 * (∑ i : Fin n, ∑ j : Fin n, (x i * y i) * (x j * y j))
        + (∑ i : Fin n, ∑ j : Fin n, (x j * x j) * (y i * y i)) := by
    have hterm : ∀ i j : Fin n,
        (x i * y j - x j * y i) ^ 2 =
          (x i * x i) * (y j * y j)
          - 2 * ((x i * y i) * (x j * y j))
          + (x j * x j) * (y i * y i) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, (x i * x i) * (y j * y j)) = normSq x * normSq y := by
    unfold normSq dot
    rw [Finset.sum_mul_sum]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, (x j * x j) * (y i * y i)) = normSq x * normSq y := by
    rw [Finset.sum_comm]
    exact h1
  have h3 : (∑ i : Fin n, ∑ j : Fin n, (x i * y i) * (x j * y j)) = (dot x y) ^ 2 := by
    unfold dot
    rw [sq, Finset.sum_mul_sum]
  rw [h1, h2, h3]
  ring

/-- Squared Cauchy-Schwarz inequality: `⟨x, y⟩² ≤ ‖x‖₂² * ‖y‖₂²`. -/
theorem dot_sq_le_normSq_mul_normSq {n : ℕ} (x y : Fin n → ℝ) :
    (dot x y) ^ 2 ≤ normSq x * normSq y := by
  have hlag := lagrange_identity x y
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (x i * y j - x j * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- **Cauchy-Schwarz Inequality**: `|⟨x, y⟩| ≤ ‖x‖₂ * ‖y‖₂`. -/
theorem abs_dot_le_l2Norm_mul_l2Norm {n : ℕ} (x y : Fin n → ℝ) :
    |dot x y| ≤ l2Norm x * l2Norm y := by
  unfold l2Norm
  rw [← Real.sqrt_mul (normSq_nonneg x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (dot_sq_le_normSq_mul_normSq x y)

/-- All-ones constant vector `onesVec n = fun _ => 1`. -/
def onesVec (n : ℕ) : Fin n → ℝ :=
  fun _ => 1

/-- `normSq (onesVec n) = n`. -/
theorem normSq_onesVec (n : ℕ) : normSq (onesVec n) = (n : ℝ) := by
  unfold normSq dot onesVec
  simp

/-- `L_1`-to-`L_2` Cauchy-Schwarz bridge: `‖x‖₁ ≤ √n * ‖x‖₂`. -/
theorem l1Norm_le_sqrt_mul_l2Norm {n : ℕ} (x : Fin n → ℝ) :
    l1Norm x ≤ Real.sqrt (n : ℝ) * l2Norm x := by
  have hcs := abs_dot_le_l2Norm_mul_l2Norm (onesVec n) (fun i => |x i|)
  have hdot : dot (onesVec n) (fun i => |x i|) = l1Norm x := by
    unfold dot onesVec l1Norm
    simp
  have hnn : 0 ≤ l1Norm x := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hnorm_abs : normSq (fun i => |x i|) = normSq x := by
    unfold normSq dot
    apply Finset.sum_congr rfl
    intro i _
    rw [← sq, sq_abs, sq]
  rw [hdot, abs_of_nonneg hnn] at hcs
  unfold l2Norm at hcs ⊢
  rw [normSq_onesVec, hnorm_abs] at hcs
  exact hcs

/-- **Total-Variation-to-`L_2` Bridge**:
`tvDist p q ≤ (1 / 2) * √n * ‖p - q‖₂`. -/
theorem tvDist_le_half_sqrt_mul_l2Norm {n : ℕ} (p q : Fin n → ℝ) :
    tvDist p q ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * l2Norm (p - q) := by
  unfold tvDist
  have h := l1Norm_le_sqrt_mul_l2Norm (p - q)
  linarith

end EuclideanCore

/-! ## Part 2: Indicator Orthogonal Decomposition & Expander Mixing Lemma -/

section ExpanderMixing

/-- Indicator vector `1_S : Fin n → ℝ` of a vertex subset `S : Finset (Fin n)`. -/
def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then 1 else 0

/-- Orthogonal projection `1_S^⊥ = 1_S - (|S| / n) • 1` onto `1^⊥`. -/
noncomputable def indPerp {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  indVec S - ((S.card : ℝ) / (n : ℝ)) • onesVec n

/-- `⟨1, 1_S⟩ = |S|`. -/
theorem dot_ones_indVec {n : ℕ} (S : Finset (Fin n)) :
    dot (onesVec n) (indVec S) = (S.card : ℝ) := by
  unfold dot onesVec indVec
  simp

/-- `‖1_S‖₂² = |S|`. -/
theorem normSq_indVec {n : ℕ} (S : Finset (Fin n)) :
    normSq (indVec S) = (S.card : ℝ) := by
  unfold normSq dot indVec
  have hterm : ∀ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) * (if i ∈ S then 1 else 0) =
      if i ∈ S then 1 else 0 := by
    intro i; split_ifs <;> norm_num
  simp_rw [hterm]
  simp

/-- Exact indicator decomposition `1_S = (|S| / n) • 1 + 1_S^⊥`. -/
theorem indVec_eq_decomp {n : ℕ} (S : Finset (Fin n)) :
    indVec S = ((S.card : ℝ) / (n : ℝ)) • onesVec n + indPerp S := by
  unfold indPerp
  abel

/-- `1_S^⊥` is strictly orthogonal to `1`: `⟨1, 1_S^⊥⟩ = 0` (for `n > 0`). -/
theorem dot_ones_indPerp {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    dot (onesVec n) (indPerp S) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold indPerp
  rw [dot_sub_right, dot_ones_indVec, dot_smul_right]
  have h11 : dot (onesVec n) (onesVec n) = (n : ℝ) := normSq_onesVec n
  rw [h11, div_mul_cancel₀ _ hn_ne, sub_self]

/-- **Exact Squared Norm of `1_S^⊥`**:
`‖1_S^⊥‖₂² = |S| * (1 - |S| / n)`. -/
theorem normSq_indPerp {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    normSq (indPerp S) = (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have h1 : dot (indVec S) (indVec S) = (S.card : ℝ) := normSq_indVec S
  have h2 : dot (onesVec n) (indVec S) = (S.card : ℝ) := dot_ones_indVec S
  have h3 : dot (onesVec n) (onesVec n) = (n : ℝ) := normSq_onesVec n
  unfold normSq indPerp
  rw [dot_sub_right, dot_comm (indVec S - _), dot_sub_right, dot_comm (indVec S),
    dot_smul_right, dot_comm (_ - _), dot_sub_right, dot_smul_left, dot_smul_left,
    dot_smul_right, dot_comm (indVec S), h1, h2, h3, dot_comm (indVec S) (onesVec n), h2]
  field_simp [hn_ne]
  ring

/-- Upper bound `‖1_S^⊥‖₂² ≤ |S|`. -/
theorem normSq_indPerp_le_card {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    normSq (indPerp S) ≤ (S.card : ℝ) := by
  rw [normSq_indPerp hn S]
  have hratio : 0 ≤ (S.card : ℝ) / (n : ℝ) := by positivity
  have hcard : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Complement indicator identity: `1_{Sᶜ} = 1 - 1_S`. -/
theorem indVec_compl {n : ℕ} (S : Finset (Fin n)) :
    indVec Sᶜ = onesVec n - indVec S := by
  funext i
  unfold indVec onesVec
  simp only [Pi.sub_apply, Finset.mem_compl]
  split_ifs <;> norm_num

/-- Bilinear edge-count functional `e(S, T) = ⟨1_S, M 1_T⟩` for a linear operator `M`. -/
def edgeCount {n : ℕ} (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (S T : Finset (Fin n)) : ℝ :=
  dot (indVec S) (M (indVec T))

/-- **Exact Edge-Discrepancy Decomposition**:
for any `d`-regular operator `M` (`M 1 = d • 1`) preserving `1^⊥`,
`e(S, T) - (d / n) * |S| * |T| = ⟨1_S^⊥, M 1_T^⊥⟩`. -/
theorem edgeCount_sub_expected {n : ℕ} (hn : 0 < n)
    (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (d : ℝ)
    (hreg : M (onesVec n) = d • onesVec n)
    (horth : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → dot (onesVec n) (M v) = 0)
    (S T : Finset (Fin n)) :
    edgeCount M S T - (d / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ) =
      dot (indPerp S) (M (indPerp T)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold edgeCount
  rw [indVec_eq_decomp S, indVec_eq_decomp T, map_add, map_smul, hreg]
  rw [dot_add_left, dot_add_right, dot_add_right]
  have h11 : dot (onesVec n) (onesVec n) = (n : ℝ) := normSq_onesVec n
  have hMT : dot (onesVec n) (M (indPerp T)) = 0 := horth (indPerp T) (dot_ones_indPerp hn T)
  have hS1 : dot (indPerp S) (onesVec n) = 0 := by
    rw [dot_comm]
    exact dot_ones_indPerp hn S
  rw [dot_smul_left, dot_smul_right, dot_smul_right, h11]
  rw [dot_smul_left, hMT, mul_zero]
  rw [dot_smul_right, dot_smul_right, hS1, mul_zero, mul_zero]
  field_simp [hn_ne]
  ring

/-- **Tight Expander Mixing Lemma**:
`|e(S, T) - (d / n) * |S| * |T|| ≤ λ * √(|S|(1 - |S|/n) * (|T|(1 - |T|/n)))`. -/
theorem expander_mixing_lemma_tight {n : ℕ} (hn : 0 < n)
    (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (d lam : ℝ)
    (hreg : M (onesVec n) = d • onesVec n)
    (horth : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → dot (onesVec n) (M v) = 0)
    (hspec : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → l2Norm (M v) ≤ lam * l2Norm v)
    (S T : Finset (Fin n)) :
    |edgeCount M S T - (d / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
      lam * Real.sqrt
        ((S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) *
          ((T.card : ℝ) * (1 - (T.card : ℝ) / (n : ℝ)))) := by
  rw [edgeCount_sub_expected hn M d hreg horth S T]
  have hcs := abs_dot_le_l2Norm_mul_l2Norm (indPerp S) (M (indPerp T))
  have hT := hspec (indPerp T) (dot_ones_indPerp hn T)
  have hmul : l2Norm (indPerp S) * l2Norm (M (indPerp T)) ≤
      lam * (l2Norm (indPerp S) * l2Norm (indPerp T)) := by
    have h1 := mul_le_mul_of_nonneg_left hT (l2Norm_nonneg (indPerp S))
    linarith
  have hsqrt :
      l2Norm (indPerp S) * l2Norm (indPerp T) =
        Real.sqrt
          ((S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) *
            ((T.card : ℝ) * (1 - (T.card : ℝ) / (n : ℝ)))) := by
    unfold l2Norm
    rw [← Real.sqrt_mul (normSq_nonneg (indPerp S)), normSq_indPerp hn S, normSq_indPerp hn T]
  rw [← hsqrt]
  linarith

/-- **Standard Expander Mixing Lemma**:
`|e(S, T) - (d / n) * |S| * |T|| ≤ λ * √(|S| * |T|)` (for `0 ≤ λ`). -/
theorem expander_mixing_lemma {n : ℕ} (hn : 0 < n)
    (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (d lam : ℝ) (hlam : 0 ≤ lam)
    (hreg : M (onesVec n) = d • onesVec n)
    (horth : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → dot (onesVec n) (M v) = 0)
    (hspec : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → l2Norm (M v) ≤ lam * l2Norm v)
    (S T : Finset (Fin n)) :
    |edgeCount M S T - (d / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
      lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  have htight := expander_mixing_lemma_tight hn M d lam hreg horth hspec S T
  have hS_nn : 0 ≤ (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) := by
    rw [← normSq_indPerp hn S]
    exact normSq_nonneg _
  have hT_nn : 0 ≤ (T.card : ℝ) * (1 - (T.card : ℝ) / (n : ℝ)) := by
    rw [← normSq_indPerp hn T]
    exact normSq_nonneg _
  have hS_le : (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) ≤ (S.card : ℝ) := by
    rw [← normSq_indPerp hn S]
    exact normSq_indPerp_le_card hn S
  have hT_le : (T.card : ℝ) * (1 - (T.card : ℝ) / (n : ℝ)) ≤ (T.card : ℝ) := by
    rw [← normSq_indPerp hn T]
    exact normSq_indPerp_le_card hn T
  have hprod :
      (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) *
        ((T.card : ℝ) * (1 - (T.card : ℝ) / (n : ℝ))) ≤ (S.card : ℝ) * (T.card : ℝ) :=
    mul_le_mul hS_le hT_le hT_nn (Nat.cast_nonneg _)
  have hsqrt_le := Real.sqrt_le_sqrt hprod
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le hlam
  linarith

/-! ## Part 3: Exact Cheeger Spectral-Gap Conductance Lower Bound -/

/-- Cut edge count identity: `e(S, Sᶜ) = d * |S| - e(S, S)`. -/
theorem edgeCount_compl_eq {n : ℕ}
    (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (d : ℝ)
    (hreg : M (onesVec n) = d • onesVec n) (S : Finset (Fin n)) :
    edgeCount M S Sᶜ = d * (S.card : ℝ) - edgeCount M S S := by
  unfold edgeCount
  rw [indVec_compl, map_sub, hreg, dot_sub_right, dot_smul_right, dot_comm, dot_ones_indVec]

/-- **Exact Cheeger Cut Lower Bound**:
`e(S, Sᶜ) ≥ (d - λ) * |S| * (1 - |S| / n)` for every vertex subset `S ⊆ Fin n`. -/
theorem cheeger_cut_lower_bound {n : ℕ} (hn : 0 < n)
    (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (d lam : ℝ)
    (hreg : M (onesVec n) = d • onesVec n)
    (horth : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → dot (onesVec n) (M v) = 0)
    (hspec : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → l2Norm (M v) ≤ lam * l2Norm v)
    (S : Finset (Fin n)) :
    (d - lam) * (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) ≤ edgeCount M S Sᶜ := by
  have htight := expander_mixing_lemma_tight hn M d lam hreg horth hspec S S
  have hS_nn : 0 ≤ (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) := by
    rw [← normSq_indPerp hn S]
    exact normSq_nonneg _
  have hsqrt_self :
      Real.sqrt ((S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) *
        ((S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)))) =
        (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) :=
    Real.sqrt_mul_self hS_nn
  rw [hsqrt_self] at htight
  have hupper :
      edgeCount M S S ≤
        (d / (n : ℝ)) * (S.card : ℝ) * (S.card : ℝ) +
          lam * ((S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ))) := by
    have hle := (abs_le.mp htight).2
    linarith
  rw [edgeCount_compl_eq M d hreg S]
  have halg :
      d * (S.card : ℝ) -
        ((d / (n : ℝ)) * (S.card : ℝ) * (S.card : ℝ) +
          lam * ((S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)))) =
        (d - lam) * (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) := by
    ring
  linarith

/-- **Cheeger Conductance Inequality (`h(G) ≥ (d - λ) / 2`)**:
for any cut `S` with `0 < |S| ≤ n / 2` and `λ ≤ d`,
`e(S, Sᶜ) / |S| ≥ (d - λ) / 2`. -/
theorem cheeger_conductance_lower_bound {n : ℕ} (hn : 0 < n)
    (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (d lam : ℝ) (hgap : lam ≤ d)
    (hreg : M (onesVec n) = d • onesVec n)
    (horth : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → dot (onesVec n) (M v) = 0)
    (hspec : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → l2Norm (M v) ≤ lam * l2Norm v)
    (S : Finset (Fin n)) (hS_pos : 0 < S.card) (hS_half : 2 * S.card ≤ n) :
    (d - lam) / 2 ≤ edgeCount M S Sᶜ / (S.card : ℝ) := by
  have hcut := cheeger_cut_lower_bound hn M d lam hreg horth hspec S
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhalf_r : 2 * (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS_half
  have hratio_le : (S.card : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos_r (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h1sub : (1 / 2 : ℝ) ≤ 1 - (S.card : ℝ) / (n : ℝ) := by linarith
  have hstep : (d - lam) / 2 * (S.card : ℝ) ≤ edgeCount M S Sᶜ := by
    have hgap_nn : 0 ≤ d - lam := by linarith
    have hmul : (d - lam) * (S.card : ℝ) * (1 / 2 : ℝ) ≤
        (d - lam) * (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h1sub (mul_nonneg hgap_nn (le_of_lt hS_pos_r))
    linarith
  exact (le_div_iff₀ hS_pos_r).mpr hstep

end ExpanderMixing

/-! ## Part 4: Cayley-Walk / Reversible Markov Total-Variation Mixing Bound -/

section MarkovTVMixing

/-- Uniform probability distribution `u(i) = 1 / n` on `Fin n`. -/
noncomputable def unifVec (n : ℕ) : Fin n → ℝ :=
  fun _ => (n : ℝ)⁻¹

/-- Probability distribution predicate on `Fin n`: `p i ≥ 0` and `∑ i, p i = 1`. -/
def IsProbDist {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1

/-- Every probability distribution satisfies `0 ≤ p i ≤ 1` pointwise. -/
theorem IsProbDist.le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) (i : Fin n) :
    p i ≤ 1 := by
  have hle : p i ≤ ∑ j : Fin n, p j :=
    Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  linarith [hp.2]

/-- `p - u` is strictly orthogonal to `1` for any probability distribution `p` (`n > 0`). -/
theorem isProbDist_sub_unif_orth {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    dot (onesVec n) (p - unifVec n) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold dot onesVec unifVec
  simp only [Pi.sub_apply, one_mul, Finset.sum_sub_distrib, hp.2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_ne, sub_self]

/-- Exact variance identity: `‖p - u‖₂² = ‖p‖₂² - 1 / n` for any probability distribution `p`. -/
theorem normSq_prob_sub_unif {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    normSq (p - unifVec n) = normSq p - (n : ℝ)⁻¹ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold normSq dot unifVec
  simp only [Pi.sub_apply]
  have hexp : ∀ i : Fin n,
      (p i - (n : ℝ)⁻¹) * (p i - (n : ℝ)⁻¹) =
        p i * p i - 2 * (n : ℝ)⁻¹ * p i + (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    intro i; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]
  ring

/-- `‖p - u‖₂² ≤ 1` (and `‖p - u‖₂ ≤ 1`) for every probability distribution `p` (`n > 0`). -/
theorem l2Norm_prob_sub_unif_le_one {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    l2Norm (p - unifVec n) ≤ 1 := by
  have hnorm_p : normSq p ≤ 1 := by
    unfold normSq dot
    calc
      ∑ i : Fin n, p i * p i ≤ ∑ i : Fin n, p i := by
        apply Finset.sum_le_sum
        intro i _
        have hle := hp.le_one i
        have hnn := hp.1 i
        nlinarith
      _ = 1 := hp.2
  have hsub : normSq (p - unifVec n) ≤ 1 := by
    rw [normSq_prob_sub_unif hn hp]
    have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    linarith
  unfold l2Norm
  calc
    Real.sqrt (normSq (p - unifVec n)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsub
    _ = 1 := Real.sqrt_one

/-- Inductive `t`-step spectral contraction on `1^⊥`:
`⟨1, P^t v⟩ = 0` and `‖P^t v‖₂ ≤ λ^t * ‖v‖₂`. -/
theorem pow_l2Norm_le {n : ℕ} (P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (lam : ℝ) (hlam : 0 ≤ lam)
    (horth : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → dot (onesVec n) (P v) = 0)
    (hspec : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → l2Norm (P v) ≤ lam * l2Norm v)
    (v : Fin n → ℝ) (hv : dot (onesVec n) v = 0) (t : ℕ) :
    dot (onesVec n) ((P ^ t) v) = 0 ∧ l2Norm ((P ^ t) v) ≤ lam ^ t * l2Norm v := by
  induction t with
  | zero =>
      simp [hv]
  | succ k ih =>
      have hstep_app : (P ^ (k + 1)) v = P ((P ^ k) v) := by
        rw [pow_succ']
        rfl
      rw [hstep_app]
      refine ⟨horth _ ih.1, ?_⟩
      calc
        l2Norm (P ((P ^ k) v)) ≤ lam * l2Norm ((P ^ k) v) := hspec _ ih.1
        _ ≤ lam * (lam ^ k * l2Norm v) := mul_le_mul_of_nonneg_left ih.2 hlam
        _ = lam ^ (k + 1) * l2Norm v := by rw [pow_succ']; ring

/-- Stationary uniform invariance under `P^t`: if `P u = u`, then `(P^t) u = u`. -/
theorem pow_unif_fixed {n : ℕ} (P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hstat : P (unifVec n) = unifVec n) (t : ℕ) :
    (P ^ t) (unifVec n) = unifVec n := by
  induction t with
  | zero => simp
  | succ k ih =>
      have hstep : (P ^ (k + 1)) (unifVec n) = P ((P ^ k) (unifVec n)) := by
        rw [pow_succ']
        rfl
      rw [hstep, ih, hstat]

/-- **Exact `t`-Step Total-Variation Mixing Bound (with initial `L_2` distance)**:
`tvDist (P^t p) u ≤ (1 / 2) * √n * λ^t * ‖p - u‖₂`. -/
theorem markov_tv_mixing_bound_exact {n : ℕ} (hn : 0 < n)
    (P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (lam : ℝ) (hlam : 0 ≤ lam)
    (hstat : P (unifVec n) = unifVec n)
    (horth : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → dot (onesVec n) (P v) = 0)
    (hspec : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → l2Norm (P v) ≤ lam * l2Norm v)
    (p : Fin n → ℝ) (hp : IsProbDist p) (t : ℕ) :
    tvDist ((P ^ t) p) (unifVec n) ≤
      (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * lam ^ t * l2Norm (p - unifVec n) := by
  have hsub : (P ^ t) p - unifVec n = (P ^ t) (p - unifVec n) := by
    rw [map_sub, pow_unif_fixed P hstat t]
  have htv := tvDist_le_half_sqrt_mul_l2Norm ((P ^ t) p) (unifVec n)
  rw [hsub] at htv
  have hcon := (pow_l2Norm_le P lam hlam horth hspec (p - unifVec n)
    (isProbDist_sub_unif_orth hn hp) t).2
  have hcoef_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by positivity
  calc
    tvDist ((P ^ t) p) (unifVec n)
        ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * l2Norm ((P ^ t) (p - unifVec n)) := htv
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * (lam ^ t * l2Norm (p - unifVec n)) :=
        mul_le_mul_of_nonneg_left hcon hcoef_nn
    _ = (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * lam ^ t * l2Norm (p - unifVec n) := by ring

/-- **Standard Cayley-Graph / Markov Total-Variation Mixing Bound**:
for any initial probability distribution `p` on `Fin n` (`n > 0`) and any `t : ℕ`,
`tvDist (P^t p) u ≤ (1 / 2) * √n * λ^t`. -/
theorem markov_tv_mixing_bound {n : ℕ} (hn : 0 < n)
    (P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (lam : ℝ) (hlam : 0 ≤ lam)
    (hstat : P (unifVec n) = unifVec n)
    (horth : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → dot (onesVec n) (P v) = 0)
    (hspec : ∀ v : Fin n → ℝ, dot (onesVec n) v = 0 → l2Norm (P v) ≤ lam * l2Norm v)
    (p : Fin n → ℝ) (hp : IsProbDist p) (t : ℕ) :
    tvDist ((P ^ t) p) (unifVec n) ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * lam ^ t := by
  have hex := markov_tv_mixing_bound_exact hn P lam hlam hstat horth hspec p hp t
  have hle1 := l2Norm_prob_sub_unif_le_one hn hp
  have hcoef_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * lam ^ t := by positivity
  have hmul :
      (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * lam ^ t * l2Norm (p - unifVec n) ≤
        (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * lam ^ t * 1 :=
    mul_le_mul_of_nonneg_left hle1 hcoef_nn
  linarith

end MarkovTVMixing

end ExpanderMixingCheeger
