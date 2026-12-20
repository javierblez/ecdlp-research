import Mathlib

/-!
# T-2481 (R64.1): Finite-r Threshold k-of-m Multi-Target Generic-Group Lower Bound

Standalone Lean 4 + Mathlib formalization of the exact finite-r threshold `k`-of-`m` multi-target
generic-group model (GGM) lower bound over a prime-order group of prime order `r` (`[Fact r.Prime]`)
with `m` independent uniform targets `n : Fin m → ZMod r`:

1. **Exact `r^(m - k)` Pinned-Fiber Cardinality** (`pinnedFiber_card`):
   For any subset `I : Finset (Fin m)` of `k = I.card` coordinates and any guesses `g : Fin m → ZMod r`,
   the fiber `{n : Fin m → ZMod r | ∀ i ∈ I, n i = g i}` has EXACT cardinality `r ^ (m - I.card)`.
2. **Exact `r^(m - d)` Rank-`d` Linear-Collision Affine Subspace Cardinality** (`affine_collision_fiber_card`
   & `affineSubspace_card`):
   For any `ZMod r`-linear map `L : (Fin m → ZMod r) →ₗ[ZMod r] (Fin q → ZMod r)` of rank `d` and
   any consistent right-hand side `b ∈ range L`, the affine collision fiber `{n | L n = b}` has
   EXACT cardinality `r ^ (m - d)`.
3. **Adaptive Threshold `k`-of-`m` Generic-Group Decision Tree Bound** (`adaptive_tree_win_card_le`,
   `threshold_ggm_bound`, `randomized_threshold_ggm_bound`):
   Formalizes adaptive linear-test GGM decision trees of depth `M` (for `t` queries and `m` targets,
   `M = Nat.choose (t + m + 1) 2`) via exact Pascal-identity induction over affine subspaces of
   codimension `c ≤ k`, proving:
   `Pr_{n ← (ZMod r)^m}[solve ≥ k of m in t queries] ≤ (∑ d ∈ range (k + 1), Nat.choose M d) / r^k`
   in `ℚ` for both deterministic and randomized adaptive GGM algorithms!
4. **Exact Shoup Specialization at `k = 1, m = 1`** (`shoup_specialization_k1_m1`):
   At `k = 1, m = 1`, `(∑ d ∈ range 2, Nat.choose (Nat.choose (t + 2) 2) d) / r^1 = (1 + Nat.choose (t + 2) 2) / r`.
5. **Asymptotic / Finite Query-Barrier Corollary** (`threshold_ggm_M_lower_bound`,
   `threshold_ggm_query_barrier`):
   For any `1 ≤ k`, `0 < ε ≤ 1` with `2 / r < ε`, achieving success probability `≥ ε` forces
   `M ≥ (ε / 3) * k * r` and `(t + m + 1)^2 ≥ (2 * ε / 3) * k * r` (hence `t + m + 1 ≥ √((2 * ε / 3) * k * r)`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace ThresholdMultiTargetGGM

open Finset
open scoped Classical

-- ============================================================================
-- Section 1: Exact r^(m - k) Pinned-Coordinate Secret Fiber Cardinality
-- ============================================================================

section PinnedFiber

variable {r : ℕ} [Fact r.Prime]

/-- The set of secret vectors `n : Fin m → ZMod r` matching guess `g` on all coordinates `i ∈ I`. -/
def pinnedFiber {m : ℕ} (I : Finset (Fin m)) (g : Fin m → ZMod r) : Finset (Fin m → ZMod r) :=
  Finset.univ.filter (fun n : Fin m → ZMod r => ∀ i ∈ I, n i = g i)

/-- **Theorem 1 (Exact `r^(m - k)` Pinned-Fiber Cardinality)**:
    For ANY coordinate subset `I : Finset (Fin m)` and ANY target guess `g : Fin m → ZMod r`,
    the pinned secret fiber has exact cardinality `r ^ (m - I.card)`. -/
theorem pinnedFiber_card {m : ℕ} (I : Finset (Fin m)) (g : Fin m → ZMod r) :
    (pinnedFiber (r := r) I g).card = r ^ (m - I.card) := by
  let e : {n : Fin m → ZMod r // ∀ i ∈ I, n i = g i} ≃ ({i : Fin m // i ∉ I} → ZMod r) :=
    { toFun := fun n j => n.1 j.1
      invFun := fun u => ⟨fun i => if h : i ∈ I then g i else u ⟨i, h⟩, by
        intro i hi; simp [hi]⟩
      left_inv := fun n => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ I
        · simp [hi, n.2 i hi]
        · simp [hi]
      right_inv := fun u => by
        funext ⟨i, hi⟩; simp [hi] }
  have hcard1 : (pinnedFiber (r := r) I g).card =
      Fintype.card {n : Fin m → ZMod r // ∀ i ∈ I, n i = g i} := by
    unfold pinnedFiber
    rw [Fintype.card_subtype]
  have hcard2 : Fintype.card {i : Fin m // i ∉ I} = m - I.card := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun i : Fin m => i ∉ I) = Finset.univ \ I := by
      ext i; simp
    rw [hfilt]
    have hdisj : Disjoint (Finset.univ \ I) I := disjoint_sdiff_self_left
    have hun : (Finset.univ \ I) ∪ I = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ I)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at hc
    omega
  rw [hcard1, Fintype.card_congr e, Fintype.card_fun, ZMod.card, hcard2]

end PinnedFiber

-- ============================================================================
-- Section 2: Exact r^(m - d) Rank-d Linear-Collision Affine Subspace Cardinality
-- ============================================================================

section LinearCollisionFiber

variable {r : ℕ} [Fact r.Prime]

/-- Cardinality of a `ZMod r`-subspace `V` of `Fin m → ZMod r` equals `r ^ finrank V`. -/
theorem submodule_card_eq_pow_finrank {m : ℕ} (V : Submodule (ZMod r) (Fin m → ZMod r)) :
    (Finset.univ.filter (fun v : Fin m → ZMod r => v ∈ V)).card =
    r ^ (Module.finrank (ZMod r) V) := by
  have h1 : (Finset.univ.filter (fun v : Fin m → ZMod r => v ∈ V)).card = Fintype.card V := by
    rw [Fintype.card_subtype]
  rw [h1, Module.card_eq_pow_finrank (K := ZMod r) (V := V), ZMod.card]

/-- Cardinality of ANY affine translate `n₀ + V` equals `r ^ finrank V`. -/
theorem affine_coset_card {m : ℕ} (V : Submodule (ZMod r) (Fin m → ZMod r))
    (n₀ : Fin m → ZMod r) :
    (Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V)).card =
    r ^ (Module.finrank (ZMod r) V) := by
  have hbij : (Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V)).card =
      (Finset.univ.filter (fun v : Fin m → ZMod r => v ∈ V)).card := by
    refine Finset.card_bij (fun n _ => n - n₀) ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢; exact hn
    · intro a _ b _ heq; exact sub_left_inj.mp heq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨v + n₀, ?_, add_sub_cancel_right v n₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
      exact hv
  rw [hbij, submodule_card_eq_pow_finrank V]

/-- **Theorem 2 (Exact `r^(m - d)` Rank-`d` Linear-Collision Affine Subspace Cardinality)**:
    For ANY `ZMod r`-linear collision system `L : (Fin m → ZMod r) →ₗ[ZMod r] (Fin q → ZMod r)`
    of rank `d = Module.finrank (ZMod r) (LinearMap.range L)` and ANY consistent RHS `b`
    (`∃ n₀, L n₀ = b`), the affine collision subspace `{n | L n = b}` has EXACT cardinality `r ^ (m - d)`! -/
theorem affine_collision_fiber_card {m q : ℕ}
    (L : (Fin m → ZMod r) →ₗ[ZMod r] (Fin q → ZMod r))
    (b : Fin q → ZMod r) (hcons : ∃ n₀ : Fin m → ZMod r, L n₀ = b) :
    (Finset.univ.filter (fun n : Fin m → ZMod r => L n = b)).card =
    r ^ (m - Module.finrank (ZMod r) (LinearMap.range L)) := by
  rcases hcons with ⟨n₀, hn₀⟩
  have hfilt :
      Finset.univ.filter (fun n : Fin m → ZMod r => L n = b) =
      Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ LinearMap.ker L) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, map_sub, hn₀,
      sub_eq_zero]
  rw [hfilt, affine_coset_card (LinearMap.ker L) n₀]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hrk
  have hker : Module.finrank (ZMod r) (LinearMap.ker L) =
      m - Module.finrank (ZMod r) (LinearMap.range L) := by omega
  rw [hker]

end LinearCollisionFiber

-- ============================================================================
-- Section 3: Adaptive Threshold k-of-m Multi-Target GGM Decision-Tree Bound
-- ============================================================================

section AdaptiveThresholdGGM

variable {r : ℕ} [Fact r.Prime]

/-- Adaptive generic-group linear-collision decision tree of depth `M` targeting `k`-of-`m` secrets:
    - `leaf I hI g`: outputs a `k`-coordinate subset `I ⊆ Fin m` (`I.card = k`) and guesses `g`.
    - `branch L b yes no`: tests whether linear collision `L n = b` holds, branching adaptively! -/
inductive AdaptiveGGMTree (r m k : ℕ) : ℕ → Type
  | leaf {M : ℕ} (I : Finset (Fin m)) (hI : I.card = k) (g : Fin m → ZMod r) :
      AdaptiveGGMTree r m k M
  | branch {M : ℕ} (L : (Fin m → ZMod r) →ₗ[ZMod r] ZMod r) (b : ZMod r)
      (yes no : AdaptiveGGMTree r m k M) : AdaptiveGGMTree r m k (M + 1)

/-- Whether adaptive GGM tree `T` wins (correctly solves all `k` output coordinates) on secret `n`. -/
def treeWins {m k : ℕ} : {M : ℕ} → AdaptiveGGMTree r m k M → (Fin m → ZMod r) → Prop
  | _, .leaf I _ g, n => ∀ i ∈ I, n i = g i
  | _, .branch L b yes no, n => if L n = b then treeWins yes n else treeWins no n

/-- Prefix binomial sum `S(M, s) = ∑ d ∈ range (s + 1), Nat.choose M d`. -/
def binomPrefix (M s : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (s + 1), Nat.choose M d

/-- Exact Pascal recurrence for `binomPrefix`: `S(M+1, s+1) = S(M, s+1) + S(M, s)`. -/
theorem binomPrefix_succ_succ (M s : ℕ) :
    binomPrefix (M + 1) (s + 1) = binomPrefix M (s + 1) + binomPrefix M s := by
  induction s with
  | zero =>
    unfold binomPrefix
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right]
    omega
  | succ s ih =>
    unfold binomPrefix at ih ⊢
    calc ∑ d ∈ Finset.range (s + 1 + 1 + 1), Nat.choose (M + 1) d
        = (∑ d ∈ Finset.range (s + 1 + 1), Nat.choose (M + 1) d) + Nat.choose (M + 1) (s + 2) :=
          Finset.sum_range_succ _ _
      _ = ((∑ d ∈ Finset.range (s + 1 + 1), Nat.choose M d) + ∑ d ∈ Finset.range (s + 1), Nat.choose M d) +
            (Nat.choose M (s + 1) + Nat.choose M (s + 2)) := by
          rw [ih, Nat.choose_succ_succ]
      _ = ((∑ d ∈ Finset.range (s + 1 + 1), Nat.choose M d) + Nat.choose M (s + 2)) +
            ((∑ d ∈ Finset.range (s + 1), Nat.choose M d) + Nat.choose M (s + 1)) := by ring
      _ = (∑ d ∈ Finset.range (s + 1 + 1 + 1), Nat.choose M d) +
            (∑ d ∈ Finset.range (s + 1 + 1), Nat.choose M d) := by
          rw [← Finset.sum_range_succ, ← Finset.sum_range_succ]

/-- Monotonicity of `binomPrefix` in `M`: `S(M, s) ≤ S(M + 1, s)`. -/
theorem binomPrefix_mono_left (M s : ℕ) : binomPrefix M s ≤ binomPrefix (M + 1) s := by
  unfold binomPrefix
  apply Finset.sum_le_sum
  intro d _
  exact Nat.choose_le_choose d (Nat.le_succ M)

/-- Cutting a `ZMod r`-subspace `V` by a linear functional `L` not vanishing on `V` drops `finrank` by 1. -/
theorem finrank_inf_ker_eq_sub_one {m : ℕ}
    (V : Submodule (ZMod r) (Fin m → ZMod r))
    (L : (Fin m → ZMod r) →ₗ[ZMod r] ZMod r)
    (hnot : ¬ V ≤ LinearMap.ker L) :
    Module.finrank (ZMod r) (V ⊓ LinearMap.ker L : Submodule (ZMod r) (Fin m → ZMod r)) + 1 =
    Module.finrank (ZMod r) V := by
  let L_res : V →ₗ[ZMod r] ZMod r := L.domRestrict V
  have hrk := LinearMap.finrank_range_add_finrank_ker L_res
  have hker_eq : Module.finrank (ZMod r) (LinearMap.ker L_res) =
      Module.finrank (ZMod r) (V ⊓ LinearMap.ker L : Submodule (ZMod r) (Fin m → ZMod r)) := by
    let e : LinearMap.ker L_res ≃ₗ[ZMod r]
        (V ⊓ LinearMap.ker L : Submodule (ZMod r) (Fin m → ZMod r)) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrange_top : LinearMap.range L_res = ⊤ := by
    have hex : ∃ v ∈ V, L v ≠ 0 := by
      by_contra hall
      apply hnot
      intro v hv
      rw [LinearMap.mem_ker]
      by_contra hne
      exact hall ⟨v, hv, hne⟩
    rcases hex with ⟨v, hv, hv0⟩
    rw [eq_top_iff]
    intro z _
    refine ⟨(z * (L v)⁻¹) • ⟨v, hv⟩, ?_⟩
    change L ((z * (L v)⁻¹) • v) = z
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv0, mul_one]
  have hrange_eq : Module.finrank (ZMod r) (LinearMap.range L_res) = 1 := by
    rw [hrange_top, finrank_top, Module.finrank_self]
  rw [hker_eq, hrange_eq] at hrk
  omega

/-- **Core Adaptive Pascal-Induction Bound on Any Affine Subspace**:
    For ANY adaptive GGM tree `T` of depth `M`, ANY threshold `k ≤ m`, and ANY affine subspace
    `n₀ + V` of codimension `c = m - finrank V ≤ k`, the number of winning secrets `n ∈ n₀ + V`
    is AT MOST `binomPrefix M (k - c) * r ^ (m - k)`! -/
theorem adaptive_tree_win_card_le {m k : ℕ} (hkm : k ≤ m) :
    ∀ {M : ℕ} (T : AdaptiveGGMTree r m k M)
      (V : Submodule (ZMod r) (Fin m → ZMod r)) (n₀ : Fin m → ZMod r),
      m - Module.finrank (ZMod r) V ≤ k →
      (Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ treeWins T n)).card ≤
      binomPrefix M (k - (m - Module.finrank (ZMod r) V)) * r ^ (m - k) := by
  intro M T
  induction T with
  | @leaf M I hI g =>
    intro V n₀ _hc
    have hsub :
        Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ treeWins (AdaptiveGGMTree.leaf (M := M) I hI g) n) ⊆
        pinnedFiber (r := r) I g := by
      rw [Finset.subset_iff]
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, _, hW⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ n, hW⟩
    have hcard : (pinnedFiber (r := r) I g).card = r ^ (m - k) := by
      rw [pinnedFiber_card, hI]
    have hbp : 1 ≤ binomPrefix M (k - (m - Module.finrank (ZMod r) V)) := by
      unfold binomPrefix
      have h0 : 0 ∈ Finset.range (k - (m - Module.finrank (ZMod r) V) + 1) :=
        Finset.mem_range.mpr (Nat.succ_pos _)
      calc 1 = Nat.choose M 0 := (Nat.choose_zero_right M).symm
        _ ≤ ∑ d ∈ Finset.range (k - (m - Module.finrank (ZMod r) V) + 1), Nat.choose M d :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    calc (Finset.univ.filter _).card
        ≤ (pinnedFiber (r := r) I g).card := Finset.card_le_card hsub
      _ = 1 * r ^ (m - k) := by rw [hcard, one_mul]
      _ ≤ binomPrefix M (k - (m - Module.finrank (ZMod r) V)) * r ^ (m - k) :=
        Nat.mul_le_mul_right _ hbp
  | @branch M L b yes no ih_yes ih_no =>
    intro V n₀ hc
    have hVle : Module.finrank (ZMod r) V ≤ m := by
      have h1 := Submodule.finrank_le V
      simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at h1
      exact h1
    by_cases hceq : m - Module.finrank (ZMod r) V = k
    · -- Codimension already equals k: entire affine coset has size r^(m - k)!
      have hsub :
          Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ treeWins (.branch L b yes no) n) ⊆
          Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V) := by
        intro n hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢; exact hn.1
      have hdim : Module.finrank (ZMod r) V = m - k := by omega
      have hcos := affine_coset_card V n₀
      rw [hdim] at hcos
      rw [hceq, Nat.sub_self]
      have hbp : binomPrefix (M + 1) 0 = 1 := by unfold binomPrefix; simp
      rw [hbp, one_mul]
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcos)
    · -- Codimension c < k: branch on whether L is constant on n₀ + V!
      have hclt : m - Module.finrank (ZMod r) V < k := lt_of_le_of_ne hc hceq
      by_cases hconst : V ≤ LinearMap.ker L
      · -- L is constant on n₀ + V (equals L n₀ for every n ∈ n₀ + V)!
        by_cases hLn : L n₀ = b
        · have hsub :
              Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ treeWins (.branch L b yes no) n) ⊆
              Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ treeWins yes n) := by
            rw [Finset.subset_iff]
            intro n hn
            rcases Finset.mem_filter.mp hn with ⟨_, hV, hW⟩
            have heq : L n = b := by
              have h0 : L (n - n₀) = 0 := hconst hV
              rw [map_sub, sub_eq_zero] at h0
              exact h0.trans hLn
            simp only [treeWins, heq, ↓reduceIte] at hW
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ n, hV, hW⟩
          exact le_trans (Finset.card_le_card hsub)
            (le_trans (ih_yes V n₀ hc)
              (Nat.mul_le_mul_right _ (binomPrefix_mono_left M _)))
        · have hsub :
              Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ treeWins (.branch L b yes no) n) ⊆
              Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ treeWins no n) := by
            rw [Finset.subset_iff]
            intro n hn
            rcases Finset.mem_filter.mp hn with ⟨_, hV, hW⟩
            have hne : L n ≠ b := by
              have h0 : L (n - n₀) = 0 := hconst hV
              rw [map_sub, sub_eq_zero] at h0
              rw [h0]; exact hLn
            simp only [treeWins, hne, ↓reduceIte] at hW
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ n, hV, hW⟩
          exact le_trans (Finset.card_le_card hsub)
            (le_trans (ih_no V n₀ hc)
              (Nat.mul_le_mul_right _ (binomPrefix_mono_left M _)))
      · -- L is NON-constant on n₀ + V: split wins into yes (codim c + 1) and no (codim c)!
        let W_yes := Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ L n = b ∧ treeWins yes n)
        let W_no := Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ L n ≠ b ∧ treeWins no n)
        have hunion :
            Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ treeWins (.branch L b yes no) n) ⊆
            W_yes ∪ W_no := by
          rw [Finset.subset_iff]
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨_, hV, hW⟩
          rw [Finset.mem_union]
          by_cases hLn : L n = b
          · left
            simp only [treeWins, hLn, ↓reduceIte] at hW
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ n, hV, hLn, hW⟩
          · right
            simp only [treeWins, hLn, ↓reduceIte] at hW
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ n, hV, hLn, hW⟩
        have hno_le : W_no.card ≤ binomPrefix M (k - (m - Module.finrank (ZMod r) V)) * r ^ (m - k) := by
          have hsub : W_no ⊆ Finset.univ.filter (fun n : Fin m → ZMod r => n - n₀ ∈ V ∧ treeWins no n) := by
            intro n hn; simp only [W_no, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
            exact ⟨hn.1, hn.2.2⟩
          exact le_trans (Finset.card_le_card hsub) (ih_no V n₀ hc)
        have hyes_le : W_yes.card ≤
            binomPrefix M (k - (m - Module.finrank (ZMod r) V) - 1) * r ^ (m - k) := by
          by_cases hne_yes : W_yes.Nonempty
          · rcases hne_yes with ⟨n₁, hn₁⟩
            simp only [W_yes, Finset.mem_filter, Finset.mem_univ, true_and] at hn₁
            let V' : Submodule (ZMod r) (Fin m → ZMod r) := V ⊓ LinearMap.ker L
            have hdim' : Module.finrank (ZMod r) V' + 1 = Module.finrank (ZMod r) V :=
              finrank_inf_ker_eq_sub_one V L hconst
            have hV'le : Module.finrank (ZMod r) V' ≤ m := by omega
            have hc' : m - Module.finrank (ZMod r) V' ≤ k := by omega
            have hsub : W_yes ⊆ Finset.univ.filter (fun n : Fin m → ZMod r => n - n₁ ∈ V' ∧ treeWins yes n) := by
              intro n hn
              simp only [W_yes, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
              refine ⟨⟨?_, ?_⟩, hn.2.2⟩
              · have : n - n₁ = (n - n₀) - (n₁ - n₀) := by abel
                rw [this]; exact V.sub_mem hn.1 hn₁.1
              · change n - n₁ ∈ LinearMap.ker L
                rw [LinearMap.mem_ker, map_sub, hn.2.1, hn₁.2.1, sub_self]
            have hih := ih_yes V' n₁ hc'
            have hidx : k - (m - Module.finrank (ZMod r) V') = k - (m - Module.finrank (ZMod r) V) - 1 := by
              omega
            rw [hidx] at hih
            exact le_trans (Finset.card_le_card hsub) hih
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne_yes, Finset.card_empty]
            exact Nat.zero_le _
        have hs_pos : ∃ s, k - (m - Module.finrank (ZMod r) V) = s + 1 :=
          ⟨k - (m - Module.finrank (ZMod r) V) - 1, by omega⟩
        rcases hs_pos with ⟨s, hs⟩
        have hstep : binomPrefix (M + 1) (s + 1) = binomPrefix M (s + 1) + binomPrefix M s :=
          binomPrefix_succ_succ M s
        calc (Finset.univ.filter _).card
            ≤ (W_yes ∪ W_no).card := Finset.card_le_card hunion
          _ ≤ W_yes.card + W_no.card := Finset.card_union_le W_yes W_no
          _ ≤ binomPrefix M (k - (m - Module.finrank (ZMod r) V) - 1) * r ^ (m - k) +
              binomPrefix M (k - (m - Module.finrank (ZMod r) V)) * r ^ (m - k) :=
            Nat.add_le_add hyes_le hno_le
          _ = (binomPrefix M (s + 1) + binomPrefix M s) * r ^ (m - k) := by
            rw [hs, Nat.add_sub_cancel]; ring
          _ = binomPrefix (M + 1) (k - (m - Module.finrank (ZMod r) V)) * r ^ (m - k) := by
            rw [← hstep, hs]

/-- **Theorem 3 (Exact Finite-`r` Adaptive Threshold `k`-of-`m` Multi-Target GGM Bound)**:
    For ANY `k ≤ m` and ANY adaptive GGM decision tree `T` with `M = Nat.choose (t + m + 1) 2`
    pair-collision comparisons (`t` queries on `m` targets + generator `P`),
    `Pr_{n ← (ZMod r)^m}[T wins ≥ k of m] ≤ (∑ d ∈ range (k + 1), Nat.choose M d) / r^k` in `ℚ`! -/
theorem threshold_ggm_bound {m k t : ℕ} (hkm : k ≤ m)
    (T : AdaptiveGGMTree r m k (Nat.choose (t + m + 1) 2)) :
    let M := Nat.choose (t + m + 1) 2
    ((Finset.univ.filter (fun n : Fin m → ZMod r => treeWins T n)).card : ℚ) / ((r : ℚ) ^ m) ≤
      ((∑ d ∈ Finset.range (k + 1), Nat.choose M d : ℕ) : ℚ) / ((r : ℚ) ^ k) := by
  intro M
  have htop_rank : Module.finrank (ZMod r) (⊤ : Submodule (ZMod r) (Fin m → ZMod r)) = m := by
    simp [finrank_top]
  have htop := adaptive_tree_win_card_le (r := r) hkm T ⊤ 0 (by rw [htop_rank, Nat.sub_self]; exact Nat.zero_le k)
  rw [htop_rank, Nat.sub_self, Nat.sub_zero] at htop
  have hfilt :
      Finset.univ.filter (fun n : Fin m → ZMod r => treeWins T n) =
      Finset.univ.filter (fun n : Fin m → ZMod r => n - 0 ∈ (⊤ : Submodule (ZMod r) (Fin m → ZMod r)) ∧ treeWins T n) := by
    ext n; simp
  rw [hfilt]
  have hcard_q : ((Finset.univ.filter (fun n : Fin m → ZMod r =>
        n - 0 ∈ (⊤ : Submodule (ZMod r) (Fin m → ZMod r)) ∧ treeWins T n)).card : ℚ) ≤
      ((binomPrefix M k : ℕ) : ℚ) * ((r : ℚ) ^ (m - k)) := by
    have := (Nat.cast_le (α := ℚ)).mpr htop
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hr_ne : (r : ℚ) ≠ 0 := ne_of_gt hr_pos
  have hpow : (r : ℚ) ^ m = (r : ℚ) ^ (m - k) * (r : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  calc ((Finset.univ.filter _).card : ℚ) / ((r : ℚ) ^ m)
      ≤ (((binomPrefix M k : ℕ) : ℚ) * ((r : ℚ) ^ (m - k))) / ((r : ℚ) ^ m) :=
        div_le_div_of_nonneg_right hcard_q (pow_nonneg (le_of_lt hr_pos) m)
    _ = ((binomPrefix M k : ℕ) : ℚ) / ((r : ℚ) ^ k) := by
        rw [hpow]
        field_simp [hr_ne]
    _ = ((∑ d ∈ Finset.range (k + 1), Nat.choose M d : ℕ) : ℚ) / ((r : ℚ) ^ k) := rfl

/-- **Randomized Adaptive GGM Bound by Averaging**:
    Averaging over any nonempty finite randomness space `Ω` preserves the exact same
    `(∑_{d=0}^k C(M, d)) / r^k` upper bound in `ℚ`! -/
theorem randomized_threshold_ggm_bound {Ω : Type*} [Fintype Ω] (hΩ : 0 < Fintype.card Ω)
    {m k t : ℕ} (hkm : k ≤ m)
    (T : Ω → AdaptiveGGMTree r m k (Nat.choose (t + m + 1) 2)) :
    let M := Nat.choose (t + m + 1) 2
    (∑ ω : Ω, ((Finset.univ.filter (fun n : Fin m → ZMod r => treeWins (T ω) n)).card : ℚ) /
        ((r : ℚ) ^ m)) / (Fintype.card Ω : ℚ) ≤
      ((∑ d ∈ Finset.range (k + 1), Nat.choose M d : ℕ) : ℚ) / ((r : ℚ) ^ k) := by
  intro M
  have hΩ_pos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr hΩ
  have hsum :
      ∑ ω : Ω, ((Finset.univ.filter (fun n : Fin m → ZMod r => treeWins (T ω) n)).card : ℚ) /
        ((r : ℚ) ^ m) ≤
      (Fintype.card Ω : ℚ) *
        (((∑ d ∈ Finset.range (k + 1), Nat.choose M d : ℕ) : ℚ) / ((r : ℚ) ^ k)) := by
    calc ∑ ω : Ω, ((Finset.univ.filter (fun n : Fin m → ZMod r => treeWins (T ω) n)).card : ℚ) /
            ((r : ℚ) ^ m)
        ≤ ∑ _ω : Ω, (((∑ d ∈ Finset.range (k + 1), Nat.choose M d : ℕ) : ℚ) / ((r : ℚ) ^ k)) :=
          Finset.sum_le_sum (fun ω _ => threshold_ggm_bound hkm (T ω))
      _ = (Fintype.card Ω : ℚ) *
            (((∑ d ∈ Finset.range (k + 1), Nat.choose M d : ℕ) : ℚ) / ((r : ℚ) ^ k)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact (div_le_iff₀ hΩ_pos).mpr (by linarith)

-- ============================================================================
-- Section 4: Exact Shoup Specialization at k = 1, m = 1
-- ============================================================================

omit [Fact r.Prime] in
/-- **Theorem 4 (Exact Shoup Specialization at `k = 1, m = 1`)**:
    For `k = 1, m = 1`, `M = C(t + 2, 2)` and `(∑_{d=0}^1 C(M, d)) / r^1 = (1 + C(t + 2, 2)) / r`! -/
theorem shoup_specialization_k1_m1 (t : ℕ) :
    let M := Nat.choose (t + 1 + 1) 2
    ((∑ d ∈ Finset.range (1 + 1), Nat.choose M d : ℕ) : ℚ) / ((r : ℚ) ^ 1) =
      ((1 + Nat.choose (t + 2) 2 : ℕ) : ℚ) / (r : ℚ) := by
  simp [Finset.sum_range_succ, pow_one]

end AdaptiveThresholdGGM

-- ============================================================================
-- Section 5: Query-Barrier Corollary: M ≥ (ε/3) k r & t + m + 1 ≥ √((2ε/3) k r)
-- ============================================================================

section QueryBarrier

/-- Exact real-valued binomial-tail bound: for `1 ≤ k ≤ M`,
    `((∑_{d=0}^k C(M, d) : ℕ) : ℝ) / r^k ≤ (3 * M / (k * r))^k`! -/
theorem binomPrefix_div_pow_le_three (M k r : ℕ) (hk : 1 ≤ k) (hM : k ≤ M) (hr : 0 < r) :
    ((binomPrefix M k : ℕ) : ℝ) / ((r : ℝ) ^ k) ≤
      (3 * (M : ℝ) / ((k : ℝ) * (r : ℝ))) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let α : ℝ := (k : ℝ) / (M : ℝ)
  have hα_pos : 0 < α := div_pos hk_pos hM_pos
  have hα_le1 : α ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hM)
  have hsum_alpha :
      α ^ k * ((binomPrefix M k : ℕ) : ℝ) ≤ (1 + α) ^ M := by
    have h1 : α ^ k * ((binomPrefix M k : ℕ) : ℝ) =
        ∑ d ∈ Finset.range (k + 1), (Nat.choose M d : ℝ) * α ^ k := by
      unfold binomPrefix
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _; ring
    have h2 : ∑ d ∈ Finset.range (k + 1), (Nat.choose M d : ℝ) * α ^ k ≤
        ∑ d ∈ Finset.range (k + 1), (Nat.choose M d : ℝ) * α ^ d := by
      apply Finset.sum_le_sum
      intro d hd
      have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hpow_le : α ^ k ≤ α ^ d := pow_le_pow_of_le_one (le_of_lt hα_pos) hα_le1 hdk
      exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    have h3 : ∑ d ∈ Finset.range (k + 1), (Nat.choose M d : ℝ) * α ^ d ≤
        ∑ d ∈ Finset.range (M + 1), (Nat.choose M d : ℝ) * α ^ d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        rw [Finset.mem_range] at hd ⊢
        omega
      · intro d _ _; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hα_pos) d)
    have hbinom : (1 + α) ^ M = ∑ d ∈ Finset.range (M + 1), (Nat.choose M d : ℝ) * α ^ d := by
      rw [add_comm, add_pow]
      apply Finset.sum_congr rfl; intro d _; ring
    linarith
  have hexp_bound : (1 + α) ^ M ≤ (3 : ℝ) ^ k := by
    have h1 : (1 + α) ^ M ≤ (Real.exp α) ^ M :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) M
    have h2 : (Real.exp α) ^ M = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      dsimp only [α]
      field_simp [ne_of_gt hM_pos]
    have h3 : (Real.exp 1) ^ k ≤ (3 : ℝ) ^ k :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (by linarith [Real.exp_one_lt_d9]) k
    linarith
  have hbp_le : ((binomPrefix M k : ℕ) : ℝ) ≤ (3 : ℝ) ^ k / α ^ k := by
    rw [le_div_iff₀ (pow_pos hα_pos k)]
    linarith
  calc ((binomPrefix M k : ℕ) : ℝ) / ((r : ℝ) ^ k)
      ≤ ((3 : ℝ) ^ k / α ^ k) / ((r : ℝ) ^ k) :=
        div_le_div_of_nonneg_right hbp_le (pow_nonneg (le_of_lt hr_pos) k)
    _ = (3 * (M : ℝ) / ((k : ℝ) * (r : ℝ))) ^ k := by
        dsimp only [α]
        rw [div_pow, div_pow, mul_pow, mul_pow]
        field_simp [ne_of_gt hk_pos, ne_of_gt hM_pos, ne_of_gt hr_pos]

/-- **Theorem 5a (Exact `M ≥ (ε / 3) * k * r` Comparison Barrier)**:
    For ANY `1 ≤ k`, `r > 0`, and target success probability `ε ∈ (2 / r, 1]`, achieving
    `ε ≤ (∑_{d=0}^k C(M, d)) / r^k` forces **`(ε / 3) * k * r ≤ M`**! -/
theorem threshold_ggm_M_lower_bound (M k r : ℕ) (ε : ℝ)
    (hk : 1 ≤ k) (hr : 0 < r) (hε1 : ε ≤ 1) (hε_gt : (2 : ℝ) / (r : ℝ) < ε)
    (hwin : ε ≤ ((binomPrefix M k : ℕ) : ℝ) / ((r : ℝ) ^ k)) :
    (ε / 3) * (k : ℝ) * (r : ℝ) ≤ (M : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := lt_trans (div_pos (by norm_num) hr_pos) hε_gt
  have hM_ge_k : k ≤ M := by
    by_contra hlt
    have hMlt : M < k := Nat.lt_of_not_ge hlt
    have hbp_eq : binomPrefix M k = 2 ^ M := by
      unfold binomPrefix
      have hsplit : ∑ d ∈ Finset.range (k + 1), Nat.choose M d =
          ∑ d ∈ Finset.range (M + 1), Nat.choose M d := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro d _ hnot
        rw [Finset.mem_range] at hnot
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hsplit, Nat.sum_range_choose]
    have hpow_le : ((binomPrefix M k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      rw [hbp_eq]
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (le_of_lt hMlt)
    have hbound : ((binomPrefix M k : ℕ) : ℝ) / ((r : ℝ) ^ k) ≤ (2 : ℝ) / (r : ℝ) := by
      calc ((binomPrefix M k : ℕ) : ℝ) / ((r : ℝ) ^ k)
          ≤ (2 : ℝ) ^ k / (r : ℝ) ^ k := div_le_div_of_nonneg_right hpow_le (pow_nonneg (le_of_lt hr_pos) k)
        _ = ((2 : ℝ) / (r : ℝ)) ^ k := (div_pow 2 (r : ℝ) k).symm
        _ ≤ ((2 : ℝ) / (r : ℝ)) ^ 1 := pow_le_pow_of_le_one (div_nonneg (by norm_num) (le_of_lt hr_pos)) (by linarith) hk
        _ = (2 : ℝ) / (r : ℝ) := pow_one _
    linarith
  have hupper := binomPrefix_div_pow_le_three M k r hk hM_ge_k hr
  have hratio : ε ≤ (3 * (M : ℝ) / ((k : ℝ) * (r : ℝ))) ^ k := le_trans hwin hupper
  by_contra hMsmall
  have hlt1 : 3 * (M : ℝ) / ((k : ℝ) * (r : ℝ)) < ε := by
    rw [div_lt_iff₀ (mul_pos hk_pos hr_pos)]
    linarith
  have hlt_pow : (3 * (M : ℝ) / ((k : ℝ) * (r : ℝ))) ^ k < ε := by
    have hnn : 0 ≤ 3 * (M : ℝ) / ((k : ℝ) * (r : ℝ)) :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) (mul_nonneg (le_of_lt hk_pos) (le_of_lt hr_pos))
    have hle1 : 3 * (M : ℝ) / ((k : ℝ) * (r : ℝ)) ≤ 1 := le_trans (le_of_lt hlt1) hε1
    calc (3 * (M : ℝ) / ((k : ℝ) * (r : ℝ))) ^ k
        ≤ (3 * (M : ℝ) / ((k : ℝ) * (r : ℝ))) ^ 1 := pow_le_pow_of_le_one hnn hle1 hk
      _ = 3 * (M : ℝ) / ((k : ℝ) * (r : ℝ)) := pow_one _
      _ < ε := hlt1
  linarith

/-- **Theorem 5b (Exact `Ω(√(k * r))` Multi-Target Query Barrier)**:
    Setting `M = Nat.choose (t + m + 1) 2`, achieving success probability `≥ ε ∈ (2 / r, 1]`
    forces `(2 * ε / 3) * k * r ≤ (t + m + 1)^2` and `√((2 * ε / 3) * k * r) ≤ t + m + 1`! -/
theorem threshold_ggm_query_barrier (t m k r : ℕ) (ε : ℝ)
    (hk : 1 ≤ k) (hr : 0 < r) (hε1 : ε ≤ 1) (hε_gt : (2 : ℝ) / (r : ℝ) < ε)
    (hwin : ε ≤ ((binomPrefix (Nat.choose (t + m + 1) 2) k : ℕ) : ℝ) / ((r : ℝ) ^ k)) :
    (2 * ε / 3) * (k : ℝ) * (r : ℝ) ≤ ((t + m + 1 : ℕ) : ℝ) ^ 2 ∧
    Real.sqrt ((2 * ε / 3) * (k : ℝ) * (r : ℝ)) ≤ ((t + m + 1 : ℕ) : ℝ) := by
  have hM := threshold_ggm_M_lower_bound (Nat.choose (t + m + 1) 2) k r ε hk hr hε1 hε_gt hwin
  have hchoose_le : 2 * Nat.choose (t + m + 1) 2 ≤ (t + m + 1) ^ 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 * ((t + m + 1) * (t + m) / 2) ≤ (t + m + 1) * (t + m) := Nat.mul_div_le _ 2
    have hmul : (t + m + 1) * (t + m) ≤ (t + m + 1) * (t + m + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    rw [sq]
    exact le_trans hdiv hmul
  have hchoose_r : 2 * ((Nat.choose (t + m + 1) 2 : ℕ) : ℝ) ≤ ((t + m + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hchoose_le
  have hsq : (2 * ε / 3) * (k : ℝ) * (r : ℝ) ≤ ((t + m + 1 : ℕ) : ℝ) ^ 2 := by linarith
  refine ⟨hsq, ?_⟩
  calc Real.sqrt ((2 * ε / 3) * (k : ℝ) * (r : ℝ))
      ≤ Real.sqrt (((t + m + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ((t + m + 1 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

end QueryBarrier

end ThresholdMultiTargetGGM
