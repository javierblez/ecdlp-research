import Mathlib

/-!
# Nearest-Point Convex Retraction, General Brouwer Fixed Points, & Nash's Equilibrium Theorem (1950)

A 100%-from-scratch Lean 4 + Mathlib formalization of convex Euclidean projection, general
compact-convex fixed-point theory, and non-cooperative game theory:

1. **Nearest-Point Projection onto Compact Convex Sets** (`sqDist`, `exists_nearest_point_retract`):
   Existence, variational characterization `∀ z ∈ K, ∑ (y_i - p_i)(z_i - p_i) ≤ 0`, non-expansiveness
   `‖proj x - proj y‖₂ ≤ ‖x - y‖₂`, continuity, and retraction property on every nonempty compact
   convex `K ⊆ ℝ^D`.
2. **Brouwer's Fixed-Point Theorem on Compact Convex Sets & Closed Balls**
   (`brouwer_compact_convex_of_simplex`, `brouwer_closedBall_of_simplex`): Exact affine simplex
   enclosure + nearest-point retraction reducing Brouwer's theorem for EVERY nonempty compact
   convex subset `K ⊆ ℝ^D` (including closed Euclidean balls `B^D`) to the standard simplex `Δ^D`.
3. **Nash's `N`-Player Mixed-Strategy Equilibrium Existence Theorem (1950)**
   (`expectedPayoff_linear_in_player`, `nash_equilibrium_of_brouwer_simplex`): Full constructive
   proof via Nash's continuous gain-reweighting self-map on the compact convex product of strategy
   simplices `∏_p Δ(m_p)` that every finite `P`-player normal-form game admits a Nash equilibrium.
4. **Zero-Sum 2-Player Saddle-Point / Minimax Equilibrium Corollary (Von Neumann 1928)**
   (`zero_sum_saddle_point_of_brouwer_simplex`): Specialization of Nash's theorem to any finite
   `m × n` payoff matrix `A` yielding an exact mixed-strategy saddle point `(x*, y*)` with
   `xᵀ A y* ≤ (x*)ᵀ A y* ≤ (x*)ᵀ A y` for all mixed strategies `x ∈ Δ^m, y ∈ Δ^n`.
-/

open Filter Topology

namespace ConvexRetractNash

/-- Standard `n`-dimensional probability simplex `Δ^n ⊆ ℝ^{n+1}`. -/
def Simplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin (n + 1), x i = 1}

/-- The Simplex Brouwer Fixed-Point Property in dimension `D`. -/
def BrouwerSimplexProp (D : ℕ) : Prop :=
  ∀ f : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ),
    ContinuousOn f (Simplex D) → Set.MapsTo f (Simplex D) (Simplex D) →
    ∃ x ∈ Simplex D, f x = x

/-! ## Section 1: Nearest-Point Convex Projection & General Compact-Convex Brouwer -/

/-- Squared Euclidean distance on `Fin D → ℝ`. -/
def sqDist {D : ℕ} (x y : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, (x i - y i) ^ 2

/-- Nearest-point projection onto any nonempty compact convex subset `K ⊆ Fin D → ℝ`:
    variational inequality, `1`-Lipschitz continuity, and retraction onto `K`. -/
theorem exists_nearest_point_retract {D : ℕ} {K : Set (Fin D → ℝ)}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    ∃ proj : (Fin D → ℝ) → (Fin D → ℝ),
      Continuous proj ∧
      (∀ y, proj y ∈ K) ∧
      (∀ x ∈ K, proj x = x) ∧
      (∀ x y, sqDist (proj x) (proj y) ≤ sqDist x y) := by
  classical
  have hsq_cont : ∀ y : Fin D → ℝ, Continuous (fun z : Fin D → ℝ => sqDist y z) := fun y => by
    unfold sqDist
    have hgen : ∀ s : Finset (Fin D), Continuous (fun z : Fin D → ℝ => ∑ i ∈ s, (y i - z i) ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t hat ih =>
        have heq : (fun z : Fin D → ℝ => ∑ i ∈ insert a t, (y i - z i) ^ 2) =
            fun z => (y a - z a) ^ 2 + ∑ i ∈ t, (y i - z i) ^ 2 :=
          funext fun z => Finset.sum_insert hat
        rw [heq]
        exact ((continuous_const.sub (continuous_apply a)).pow 2).add ih
    exact hgen Finset.univ
  have hex : ∀ y : Fin D → ℝ, ∃ p ∈ K, ∀ z ∈ K, sqDist y p ≤ sqDist y z := fun y =>
    hK_comp.exists_isMinOn hK_ne (hsq_cont y).continuousOn
  let proj : (Fin D → ℝ) → (Fin D → ℝ) := fun y => (hex y).choose
  have hproj_mem : ∀ y, proj y ∈ K := fun y => (hex y).choose_spec.1
  have hproj_min : ∀ y, ∀ z ∈ K, sqDist y (proj y) ≤ sqDist y z := fun y => (hex y).choose_spec.2
  have hvar : ∀ (y : Fin D → ℝ), ∀ z ∈ K, ∑ i : Fin D, (y i - proj y i) * (z i - proj y i) ≤ 0 := by
    intro y z hz
    by_contra hpos; push Not at hpos
    set ip := ∑ i : Fin D, (y i - proj y i) * (z i - proj y i)
    set n2 := ∑ i : Fin D, (z i - proj y i) ^ 2
    have hn2_nn : 0 ≤ n2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    let t : ℝ := min 1 (ip / (n2 + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hzt : (1 - t) • proj y + t • z ∈ K := hK_conv (hproj_mem y) hz (by linarith) (le_of_lt ht0) (by ring)
    have hmin := hproj_min y _ hzt
    have hexp : sqDist y ((1 - t) • proj y + t • z) = sqDist y (proj y) - 2 * t * ip + t ^ 2 * n2 := by
      unfold sqDist; dsimp only [ip, n2]
      have hterm : ∀ i : Fin D, (y i - ((1 - t) * proj y i + t * z i)) ^ 2 =
          (y i - proj y i) ^ 2 - 2 * t * ((y i - proj y i) * (z i - proj y i)) + t ^ 2 * (z i - proj y i) ^ 2 :=
        fun i => by ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp] at hmin
    have htn2 : t * (n2 + 1) ≤ ip := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    nlinarith
  have hnonexp : ∀ x y : Fin D → ℝ, sqDist (proj x) (proj y) ≤ sqDist x y := by
    intro x y
    have h1 := hvar x (proj y) (hproj_mem y)
    have h2 := hvar y (proj x) (hproj_mem x)
    have hsum : ∑ i : Fin D, (proj x i - proj y i) ^ 2 ≤
        ∑ i : Fin D, (x i - y i) * (proj x i - proj y i) := by
      have hid : ∀ i : Fin D, (proj x i - proj y i) ^ 2 - (x i - y i) * (proj x i - proj y i) =
          (x i - proj x i) * (proj y i - proj x i) + (y i - proj y i) * (proj x i - proj y i) :=
        fun i => by ring
      have hdiff : (∑ i : Fin D, (proj x i - proj y i) ^ 2) -
          (∑ i : Fin D, (x i - y i) * (proj x i - proj y i)) =
          (∑ i : Fin D, (x i - proj x i) * (proj y i - proj x i)) +
          (∑ i : Fin D, (y i - proj y i) * (proj x i - proj y i)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hid i
      linarith
    have hcs : ∑ i : Fin D, (x i - y i) * (proj x i - proj y i) ≤
        (1 / 2) * sqDist x y + (1 / 2) * sqDist (proj x) (proj y) := by
      unfold sqDist
      have hpt : ∀ i : Fin D, (x i - y i) * (proj x i - proj y i) ≤
          (1 / 2) * (x i - y i) ^ 2 + (1 / 2) * (proj x i - proj y i) ^ 2 := fun i => by
        nlinarith [sq_nonneg ((x i - y i) - (proj x i - proj y i))]
      calc ∑ i : Fin D, (x i - y i) * (proj x i - proj y i)
          ≤ ∑ i : Fin D, ((1 / 2) * (x i - y i) ^ 2 + (1 / 2) * (proj x i - proj y i) ^ 2) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (1 / 2) * (∑ i : Fin D, (x i - y i) ^ 2) + (1 / 2) * (∑ i : Fin D, (proj x i - proj y i) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold sqDist at hcs ⊢; linarith
  have hcont : Continuous proj := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (Real.sqrt (D : ℝ) + 1), by positivity, fun y hy => ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    have hsq_le : (proj y i - proj x i) ^ 2 ≤ sqDist y x :=
      le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (proj y j - proj x j)) (Finset.mem_univ i))
        (hnonexp y x)
    have hsq_y : sqDist y x ≤ (D : ℝ) * (ε / (Real.sqrt (D : ℝ) + 1)) ^ 2 := by
      unfold sqDist
      calc ∑ j : Fin D, (y j - x j) ^ 2
          ≤ ∑ _j : Fin D, (ε / (Real.sqrt (D : ℝ) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj := (dist_pi_lt_iff (by positivity)).mp hy j
            rw [Real.dist_eq] at hj
            have h1 : |y j - x j| ^ 2 ≤ (ε / (Real.sqrt (D : ℝ) + 1)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hj) 2
            rwa [sq_abs] at h1
        _ = (D : ℝ) * (ε / (Real.sqrt (D : ℝ) + 1)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hbound : (D : ℝ) * (ε / (Real.sqrt (D : ℝ) + 1)) ^ 2 < ε ^ 2 := by
      have hsqrt_le : (D : ℝ) < (Real.sqrt (D : ℝ) + 1) ^ 2 := by
        have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
        have hnn : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
        nlinarith
      rw [div_pow]
      have hden_pos : 0 < (Real.sqrt (D : ℝ) + 1) ^ 2 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      nlinarith [sq_pos_of_pos hε]
    have hlt_sq : |proj y i - proj x i| ^ 2 < ε ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (proj y i - proj x i), sq_nonneg (|proj y i - proj x i| - ε)]
  have hfix : ∀ x ∈ K, proj x = x := fun x hx => by
    have h0 : sqDist x (proj x) ≤ 0 := by simpa [sqDist] using hproj_min x x hx
    funext i
    have hi : (x i - proj x i) ^ 2 ≤ 0 :=
      le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (x j - proj x j)) (Finset.mem_univ i)) h0
    linarith [sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))]
  exact ⟨proj, hcont, hproj_mem, hfix, hnonexp⟩

private lemma continuous_finset_sum' {ι X : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {ι X : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have heq : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x :=
      funext fun x => Finset.prod_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Brouwer's Fixed-Point Theorem on Every Nonempty Compact Convex `K ⊆ ℝ^D`** (from `Δ^D`):
    Via affine enclosure of `K` in `Δ^D` and nearest-point convex retraction. -/
theorem brouwer_compact_convex_of_simplex {D : ℕ} (hBr : BrouwerSimplexProp D)
    {K : Set (Fin D → ℝ)} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {f : (Fin D → ℝ) → (Fin D → ℝ)} (hf_cont : ContinuousOn f K) (hf_maps : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨R, hR_pos, hR_bd⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∀ i : Fin D, |x i| ≤ R := by
    obtain ⟨B, hB⟩ := hK_comp.isBounded.subset_closedBall 0
    refine ⟨max B 1, by positivity, fun x hx i => ?_⟩
    have h1 := Metric.mem_closedBall.mp (hB hx)
    rw [dist_zero_right] at h1
    have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    linarith [le_max_left B 1]
  let S_scale : ℝ := (2 * ((D : ℝ) + 1)) * R
  have hS_pos : 0 < S_scale := by positivity
  let toSimp : (Fin D → ℝ) → (Fin (D + 1) → ℝ) := fun x j =>
    if h : j.1 < D then (x ⟨j.1, h⟩ + R) / S_scale
    else 1 - ∑ i : Fin D, (x i + R) / S_scale
  let fromSimp : (Fin (D + 1) → ℝ) → (Fin D → ℝ) := fun z i =>
    S_scale * z i.castSucc - R
  have hfrom_to : ∀ x : Fin D → ℝ, fromSimp (toSimp x) = x := fun x => by
    funext i; dsimp only [fromSimp, toSimp]
    have hi : i.castSucc.1 < D := i.2
    rw [dite_eq_left hi]
    have hidx : (⟨i.castSucc.1, hi⟩ : Fin D) = i := Fin.ext rfl
    rw [hidx, mul_div_cancel₀ _ (ne_of_gt hS_pos)]; ring
  have hto_simp : ∀ x ∈ K, toSimp x ∈ Simplex D := by
    intro x hx
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only [toSimp]
      split_ifs with hj
      · have := (abs_le.mp (hR_bd x hx ⟨j.1, hj⟩)).1
        exact div_nonneg (by linarith) (le_of_lt hS_pos)
      · have hsum_le : ∑ i : Fin D, (x i + R) / S_scale ≤ 1 := by
          rw [← Finset.sum_div, div_le_one hS_pos]
          calc ∑ i : Fin D, (x i + R) ≤ ∑ _i : Fin D, (2 * R) :=
                Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (hR_bd x hx i)).2]
            _ = (D : ℝ) * (2 * R) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            _ ≤ S_scale := by dsimp only [S_scale]; nlinarith
        linarith
    · rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin D, toSimp x i.castSucc = (x i + R) / S_scale := fun i => by
        simp [toSimp, i.2]
      have hlast : toSimp x (Fin.last D) = 1 - ∑ i : Fin D, (x i + R) / S_scale := by
        simp [toSimp]
      simp_rw [hcast, hlast]; ring
  obtain ⟨proj, hproj_cont, hproj_mem, hproj_fix, _⟩ := exists_nearest_point_retract hK_ne hK_comp hK_conv
  let g : (Fin (D + 1) → ℝ) → (Fin (D + 1) → ℝ) := fun z => toSimp (f (proj (fromSimp z)))
  have hto_cont : Continuous toSimp := continuous_pi fun j => by
    dsimp only [toSimp]
    split_ifs with hj
    · exact ((continuous_apply (A := fun _ : Fin D => ℝ) ⟨j.1, hj⟩).add continuous_const).div_const S_scale
    · exact continuous_const.sub (continuous_finset_sum' Finset.univ
        (fun (i : Fin D) (x : Fin D → ℝ) => (x i + R) / S_scale) fun i _ =>
        ((continuous_apply (A := fun _ : Fin D => ℝ) i).add continuous_const).div_const S_scale)
  have hfrom_cont : Continuous fromSimp := continuous_pi fun i =>
    (continuous_const.mul (continuous_apply i.castSucc)).sub continuous_const
  have hg_cont : ContinuousOn g (Simplex D) :=
    hto_cont.comp_continuousOn (hf_cont.comp (hproj_cont.comp hfrom_cont).continuousOn fun z _ => hproj_mem _)
  have hg_maps : Set.MapsTo g (Simplex D) (Simplex D) := fun z _ =>
    hto_simp _ (hf_maps (hproj_mem _))
  obtain ⟨z, _, hz_fix⟩ := hBr g hg_cont hg_maps
  let x := proj (fromSimp z)
  have hxK : x ∈ K := hproj_mem _
  have hfx_eq : f x = fromSimp z := by
    have := congrArg fromSimp hz_fix
    simpa [g, x, hfrom_to] using this
  have hx_eq : x = f x := by
    have h1 : proj (f x) = f x := hproj_fix (f x) (hf_maps hxK)
    conv_lhs at h1 => rw [hfx_eq]
    exact h1
  exact ⟨x, hxK, hx_eq.symm⟩

/-- **Brouwer's Fixed-Point Theorem on Any Closed Euclidean Ball `B(0, R) ⊆ ℝ^D`**. -/
theorem brouwer_closedBall_of_simplex {D : ℕ} (hBr : BrouwerSimplexProp D)
    {R : ℝ} (hR : 0 ≤ R) {f : (Fin D → ℝ) → (Fin D → ℝ)}
    (hf_cont : ContinuousOn f {x | sqDist 0 x ≤ R ^ 2})
    (hf_maps : Set.MapsTo f {x | sqDist 0 x ≤ R ^ 2} {x | sqDist 0 x ≤ R ^ 2}) :
    ∃ x ∈ {x : Fin D → ℝ | sqDist 0 x ≤ R ^ 2}, f x = x := by
  let B : Set (Fin D → ℝ) := {x | sqDist 0 x ≤ R ^ 2}
  have hB_ne : B.Nonempty := ⟨0, by simp [B, sqDist]; positivity⟩
  have hB_comp : IsCompact B := by
    have hsub : B ⊆ Set.pi Set.univ (fun _ : Fin D => Set.Icc (-R) R) := by
      intro x hx i _
      have hi : (0 - x i) ^ 2 ≤ R ^ 2 :=
        le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (0 - x j)) (Finset.mem_univ i)) hx
      have hsq : |x i| ^ 2 ≤ R ^ 2 := by simpa [sq_abs] using hi
      have habs : |x i| ≤ R := by nlinarith [abs_nonneg (x i), sq_nonneg (|x i| - R)]
      exact abs_le.mp habs
    have hclosed : IsClosed B :=
      isClosed_le (continuous_finset_sum' Finset.univ _ fun i _ =>
        (continuous_const.sub (continuous_apply i)).pow 2) continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    change sqDist 0 (a • x + b • y) ≤ R ^ 2
    have hterm : ∀ i : Fin D, (0 - (a * x i + b * y i)) ^ 2 ≤ a * (0 - x i) ^ 2 + b * (0 - y i) ^ 2 := fun i => by
      have hid : a * (0 - x i) ^ 2 + b * (0 - y i) ^ 2 - (0 - (a * x i + b * y i)) ^ 2 =
          a * b * (x i - y i) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        rw [hb']; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x i - y i)]
    calc sqDist 0 (a • x + b • y)
        ≤ ∑ i : Fin D, (a * (0 - x i) ^ 2 + b * (0 - y i) ^ 2) := by
          unfold sqDist; simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_le_sum fun i _ => hterm i
      _ = a * sqDist 0 x + b * sqDist 0 y := by
          unfold sqDist; simp only [Pi.zero_apply]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * R ^ 2 + b * R ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = R ^ 2 := by rw [← add_mul, hab, one_mul]
  exact brouwer_compact_convex_of_simplex hBr hB_ne hB_comp hB_conv hf_cont hf_maps

/-- **Brouwer's No-Retraction Theorem (`D ≥ 1`)**:
    There is NO continuous retraction from the closed unit ball `B^D = {x | sqDist 0 x ≤ 1}`
    onto its boundary sphere `S^{D-1} = {x | sqDist 0 x = 1}`. -/
theorem no_retraction_ball_to_sphere_of_simplex {D : ℕ} (hBr : BrouwerSimplexProp D)
    {r : (Fin D → ℝ) → (Fin D → ℝ)}
    (hr_cont : ContinuousOn r {x | sqDist 0 x ≤ 1})
    (hr_sphere : ∀ x, sqDist 0 x ≤ 1 → sqDist 0 (r x) = 1)
    (hr_fix : ∀ x, sqDist 0 x = 1 → r x = x) : False := by
  let f : (Fin D → ℝ) → (Fin D → ℝ) := fun x => -r x
  have hf_cont : ContinuousOn f {x | sqDist 0 x ≤ 1} := hr_cont.neg
  have hf_maps : Set.MapsTo f {x | sqDist 0 x ≤ 1} {x | sqDist 0 x ≤ 1} := fun x hx => by
    change sqDist 0 (-r x) ≤ 1
    have hsq : sqDist 0 (-r x) = sqDist 0 (r x) := by
      unfold sqDist; refine Finset.sum_congr rfl fun i _ => by simp [Pi.neg_apply]
    rw [hsq, hr_sphere x hx]
  obtain ⟨x, hxB, hfx⟩ := brouwer_closedBall_of_simplex hBr (R := 1) (by positivity)
    (by simpa using hf_cont) (by simpa using hf_maps)
  have hx_le : sqDist 0 x ≤ 1 := by simpa using hxB
  have hsq_x : sqDist 0 x = 1 := by
    have h1 : sqDist 0 x = sqDist 0 (-r x) := congrArg (sqDist 0) hfx.symm
    rw [h1]
    have h2 : sqDist 0 (-r x) = sqDist 0 (r x) := by
      unfold sqDist; refine Finset.sum_congr rfl fun i _ => by simp [Pi.neg_apply]
    rw [h2, hr_sphere x hx_le]
  have hrx : r x = x := hr_fix x hsq_x
  have hneg : -x = x := by simpa [f, hrx] using hfx
  have hx0 : x = 0 := by
    funext i
    have hi : (-x) i = x i := congrFun hneg i
    rw [Pi.neg_apply] at hi
    rw [Pi.zero_apply]
    linarith
  rw [hx0] at hsq_x
  simp [sqDist] at hsq_x

/-! ## Section 2: Nash's `N`-Player Equilibrium Existence Theorem (1950) & Minimax Corollary -/

/-- A finite `P`-player normal-form strategic game with `m p ≥ 1` pure actions for each player `p`. -/
structure FiniteGame (P : ℕ) where
  m : Fin P → ℕ
  hm : ∀ p, 1 ≤ m p
  u : (p : Fin P) → ((q : Fin P) → Fin (m q)) → ℝ

/-- A mixed strategy profile assigns each player `p` a probability distribution over `Fin (m p)`. -/
def IsMixedProfile {P : ℕ} (G : FiniteGame P) (x : ∀ p : Fin P, Fin (G.m p) → ℝ) : Prop :=
  ∀ p : Fin P, (∀ s : Fin (G.m p), 0 ≤ x p s) ∧ ∑ s : Fin (G.m p), x p s = 1

/-- Expected payoff of player `p` under mixed strategy profile `x`. -/
def expectedPayoff {P : ℕ} (G : FiniteGame P) (p : Fin P)
    (x : ∀ q : Fin P, Fin (G.m q) → ℝ) : ℝ :=
  ∑ a : (∀ q : Fin P, Fin (G.m q)), (∏ q : Fin P, x q (a q)) * G.u p a

/-- Multilinearity of expected payoff in player `p`'s mixed strategy. -/
lemma expectedPayoff_linear_in_player {P : ℕ} (G : FiniteGame P) (p : Fin P)
    (x : ∀ q : Fin P, Fin (G.m q) → ℝ) :
    expectedPayoff G p x =
      ∑ s : Fin (G.m p), x p s * expectedPayoff G p (Function.update x p (Pi.single s 1)) := by
  classical
  unfold expectedPayoff
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (a p)]
  · have hprod : (∏ q : Fin P, x q (a q)) =
        x p (a p) * ∏ q : Fin P, (Function.update x p (Pi.single (a p) 1)) q (a q) := by
      have h1 := Finset.mul_prod_erase Finset.univ (fun q => x q (a q)) (Finset.mem_univ p)
      have h2 := Finset.mul_prod_erase Finset.univ
        (fun q => (Function.update x p (Pi.single (a p) 1)) q (a q)) (Finset.mem_univ p)
      have hrest : ∏ q ∈ Finset.univ.erase p, (Function.update x p (Pi.single (a p) 1)) q (a q) =
          ∏ q ∈ Finset.univ.erase p, x q (a q) :=
        Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
      rw [← h1, ← h2, hrest, Function.update_self, Pi.single_eq_same, one_mul]
    rw [hprod]; ring
  · intro s _ hs
    have hzero : ∏ q : Fin P, (Function.update x p (Pi.single s 1)) q (a q) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) (by rw [Function.update_self, Pi.single_eq_of_ne (Ne.symm hs)])
    rw [hzero]; ring
  · intro h; exact (h (Finset.mem_univ (a p))).elim

/-- **Nash's `N`-Player Mixed-Strategy Equilibrium Existence Theorem (1950)** (100% from scratch):
    From Brouwer's simplex fixed-point theorem in total dimension `D = ∑_p m_p`, every finite
    `P`-player normal-form game admits a mixed-strategy Nash equilibrium. -/
theorem nash_equilibrium_of_brouwer_simplex {P : ℕ} (G : FiniteGame P)
    (hBr : BrouwerSimplexProp (Fintype.card (Σ p : Fin P, Fin (G.m p)))) :
    ∃ x : ∀ p : Fin P, Fin (G.m p) → ℝ,
      IsMixedProfile G x ∧
      ∀ (p : Fin P) (y : Fin (G.m p) → ℝ),
        (∀ s, 0 ≤ y s) → ∑ s, y s = 1 →
        expectedPayoff G p (Function.update x p y) ≤ expectedPayoff G p x := by
  classical
  let D : ℕ := Fintype.card (Σ p : Fin P, Fin (G.m p))
  let eIdx : Fin D ≃ (Σ p : Fin P, Fin (G.m p)) := (Fintype.equivFin _).symm
  let pack : (∀ p : Fin P, Fin (G.m p) → ℝ) → (Fin D → ℝ) := fun x i => x (eIdx i).1 (eIdx i).2
  let unpack : (Fin D → ℝ) → (∀ p : Fin P, Fin (G.m p) → ℝ) := fun v p s => v (eIdx.symm ⟨p, s⟩)
  have hunpack_pack : ∀ (x : ∀ p : Fin P, Fin (G.m p) → ℝ) (p : Fin P) (s : Fin (G.m p)),
      unpack (pack x) p s = x p s := fun x p s => by
    dsimp only [pack, unpack]
    have h : eIdx (eIdx.symm ⟨p, s⟩) = ⟨p, s⟩ := eIdx.apply_symm_apply ⟨p, s⟩
    generalize eIdx (eIdx.symm ⟨p, s⟩) = q at h ⊢
    subst h; rfl
  let K : Set (Fin D → ℝ) := {v | IsMixedProfile G (unpack v)}
  have hK_ne : K.Nonempty := by
    let x₀ : ∀ p : Fin P, Fin (G.m p) → ℝ := fun p => Pi.single ⟨0, G.hm p⟩ 1
    refine ⟨pack x₀, fun p => ?_⟩
    simp only [hunpack_pack]
    refine ⟨fun s => ?_, by simp [x₀]⟩
    dsimp only [x₀]; by_cases h : s = ⟨0, G.hm p⟩ <;> simp [h]
  have hK_comp : IsCompact K := by
    have hsub : K ⊆ Set.pi Set.univ (fun _ : Fin D => Set.Icc (0 : ℝ) 1) := by
      intro v hv i _
      have hp := hv (eIdx i).1
      have hval : unpack v (eIdx i).1 (eIdx i).2 = v i := by simp [unpack]
      refine ⟨hval ▸ hp.1 (eIdx i).2, ?_⟩
      have hle := Finset.single_le_sum (fun s _ => hp.1 s) (Finset.mem_univ (eIdx i).2)
      linarith [hp.2, hval]
    have hclosed : IsClosed K := by
      have heq : K = ⋂ p : Fin P,
          ((⋂ s : Fin (G.m p), {v : Fin D → ℝ | 0 ≤ v (eIdx.symm ⟨p, s⟩)}) ∩
            {v : Fin D → ℝ | ∑ s : Fin (G.m p), v (eIdx.symm ⟨p, s⟩) = 1}) := by
        ext v; simp [K, IsMixedProfile, unpack]
      rw [heq]
      exact isClosed_iInter fun p =>
        (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply _)).inter
          (isClosed_eq (continuous_finset_sum' Finset.univ _ fun s _ => continuous_apply _) continuous_const)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hK_conv : Convex ℝ K := by
    intro v hv w hw a b ha hb hab p
    refine ⟨fun s => by
      dsimp only [unpack, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha ((hv p).1 s)) (mul_nonneg hb ((hw p).1 s)), ?_⟩
    dsimp only [unpack, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hv p).2, (hw p).2]
    linarith
  let gain : (p : Fin P) → (Fin D → ℝ) → Fin (G.m p) → ℝ := fun p v s =>
    max 0 (expectedPayoff G p (Function.update (unpack v) p (Pi.single s 1)) - expectedPayoff G p (unpack v))
  let Φ : (Fin D → ℝ) → (Fin D → ℝ) := fun v =>
    pack fun p s => (unpack v p s + gain p v s) / (1 + ∑ t : Fin (G.m p), gain p v t)
  have hU_cont : ∀ p : Fin P, Continuous (fun v : Fin D → ℝ => expectedPayoff G p (unpack v)) := fun p => by
    unfold expectedPayoff
    exact continuous_finset_sum' Finset.univ _ fun a _ =>
      (continuous_finset_prod' Finset.univ _ fun q _ => continuous_apply _).mul continuous_const
  have hU_upd_cont : ∀ (p : Fin P) (s : Fin (G.m p)),
      Continuous (fun v : Fin D → ℝ => expectedPayoff G p (Function.update (unpack v) p (Pi.single s 1))) := by
    intro p s; unfold expectedPayoff
    refine continuous_finset_sum' Finset.univ _ fun a _ =>
      (continuous_finset_prod' Finset.univ _ fun q _ => ?_).mul continuous_const
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne hqp]; exact continuous_apply _
  have hgain_cont : ∀ (p : Fin P) (s : Fin (G.m p)), Continuous (fun v => gain p v s) := fun p s =>
    continuous_const.max ((hU_upd_cont p s).sub (hU_cont p))
  have hΦ_cont : Continuous Φ := continuous_pi fun i => by
    dsimp only [Φ, pack]
    refine Continuous.div ?_ ?_ fun v => ?_
    · exact (continuous_apply _).add (hgain_cont _ _)
    · exact continuous_const.add (continuous_finset_sum' Finset.univ _ fun t _ => hgain_cont _ t)
    · have hnn : 0 ≤ ∑ t : Fin (G.m (eIdx i).1), gain (eIdx i).1 v t :=
        Finset.sum_nonneg fun t _ => le_max_left _ _
      exact ne_of_gt (by linarith : 0 < 1 + ∑ t : Fin (G.m (eIdx i).1), gain (eIdx i).1 v t)
  have hΦ_maps : Set.MapsTo Φ K K := fun v hv p => by
    have hden_pos : 0 < 1 + ∑ t : Fin (G.m p), gain p v t := by
      have hnn : 0 ≤ ∑ t : Fin (G.m p), gain p v t := Finset.sum_nonneg fun t _ => le_max_left _ _
      linarith
    rw [show unpack (Φ v) p = fun s => (unpack v p s + gain p v s) / (1 + ∑ t, gain p v t) by
      funext s; dsimp only [Φ]
      exact hunpack_pack (fun q t => (unpack v q t + gain q v t) / (1 + ∑ r, gain q v r)) p s]
    refine ⟨fun s => div_nonneg (add_nonneg ((hv p).1 s) (le_max_left _ _)) (le_of_lt hden_pos), ?_⟩
    rw [← Finset.sum_div, Finset.sum_add_distrib, (hv p).2, div_self (ne_of_gt hden_pos)]
  obtain ⟨v, hvK, hv_fix⟩ := brouwer_compact_convex_of_simplex hBr hK_ne hK_comp hK_conv hΦ_cont.continuousOn hΦ_maps
  let x := unpack v
  have hgain_zero : ∀ (p : Fin P) (s : Fin (G.m p)), gain p v s = 0 := by
    intro p
    set Gp := ∑ t : Fin (G.m p), gain p v t
    have hGp_nn : 0 ≤ Gp := Finset.sum_nonneg fun t _ => le_max_left _ _
    have hGp_zero : Gp = 0 := by
      by_contra hne
      have hGp_pos : 0 < Gp := lt_of_le_of_ne hGp_nn (Ne.symm hne)
      have hstrict_supp : ∀ s : Fin (G.m p), 0 < x p s →
          expectedPayoff G p x < expectedPayoff G p (Function.update x p (Pi.single s 1)) := by
        intro s hs
        have hfix_s : (x p s + gain p v s) / (1 + Gp) = x p s := by
          have h1 := congrArg (fun w => unpack w p s) hv_fix
          have h2 := hunpack_pack (fun q t => (unpack v q t + gain q v t) / (1 + ∑ r, gain q v r)) p s
          exact h2.symm.trans h1
        have hg_eq : gain p v s = Gp * x p s := by
          have := (div_eq_iff (by linarith : 1 + Gp ≠ 0)).mp hfix_s
          linarith
        have hg_pos : 0 < gain p v s := by rw [hg_eq]; exact mul_pos hGp_pos hs
        have hmax : max 0 (expectedPayoff G p (Function.update x p (Pi.single s 1)) - expectedPayoff G p x) > 0 :=
          hg_pos
        linarith [(lt_max_iff.mp hmax).resolve_left (lt_irrefl 0)]
      let supp : Finset (Fin (G.m p)) := Finset.univ.filter (fun s => 0 < x p s)
      have hsupp_ne : supp.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hx0 : ∀ s, x p s = 0 := fun s => by
          have hnot : ¬ 0 < x p s := fun h => by
            have : s ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩
            rw [hempty] at this; exact Finset.notMem_empty _ this
          linarith [(hvK p).1 s]
        have hsum0 : ∑ s : Fin (G.m p), x p s = 0 := Finset.sum_eq_zero fun s _ => hx0 s
        linarith [(hvK p).2]
      have hU_supp : expectedPayoff G p x =
          ∑ s ∈ supp, x p s * expectedPayoff G p (Function.update x p (Pi.single s 1)) := by
        rw [expectedPayoff_linear_in_player G p x]
        symm
        refine Finset.sum_subset (Finset.subset_univ supp) fun s _ hs => ?_
        have hnot : ¬ 0 < x p s := fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
        have hx0 : x p s = 0 := le_antisymm (not_lt.mp hnot) ((hvK p).1 s)
        rw [hx0, zero_mul]
      have hsum_supp : ∑ s ∈ supp, x p s = 1 := by
        rw [← (hvK p).2]
        refine Finset.sum_subset (Finset.subset_univ supp) fun s _ hs => ?_
        have hnot : ¬ 0 < x p s := fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
        exact le_antisymm (not_lt.mp hnot) ((hvK p).1 s)
      have hlt : ∑ s ∈ supp, x p s * expectedPayoff G p x <
          ∑ s ∈ supp, x p s * expectedPayoff G p (Function.update x p (Pi.single s 1)) :=
        Finset.sum_lt_sum_of_nonempty hsupp_ne fun s hs =>
          mul_lt_mul_of_pos_left (hstrict_supp s (Finset.mem_filter.mp hs).2) (Finset.mem_filter.mp hs).2
      rw [← Finset.sum_mul, hsum_supp, one_mul, ← hU_supp] at hlt
      exact lt_irrefl _ hlt
    intro s
    have hle : gain p v s ≤ Gp :=
      Finset.single_le_sum (f := fun t => gain p v t) (fun t _ => le_max_left _ _) (Finset.mem_univ s)
    exact le_antisymm (hGp_zero ▸ hle) (le_max_left _ _)
  refine ⟨x, hvK, fun p y hy_nn hy_sum => ?_⟩
  have hpure : ∀ s : Fin (G.m p), expectedPayoff G p (Function.update x p (Pi.single s 1)) ≤ expectedPayoff G p x := by
    intro s
    have hg0 := hgain_zero p s
    have hle := le_max_right (0 : ℝ) (expectedPayoff G p (Function.update x p (Pi.single s 1)) - expectedPayoff G p x)
    linarith
  rw [expectedPayoff_linear_in_player G p (Function.update x p y)]
  calc ∑ s : Fin (G.m p), (Function.update x p y) p s *
          expectedPayoff G p (Function.update (Function.update x p y) p (Pi.single s 1))
      = ∑ s : Fin (G.m p), y s * expectedPayoff G p (Function.update x p (Pi.single s 1)) :=
          Finset.sum_congr rfl fun s _ => by rw [Function.update_self, Function.update_idem]
    _ ≤ ∑ s : Fin (G.m p), y s * expectedPayoff G p x :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpure s) (hy_nn s)
    _ = expectedPayoff G p x := by rw [← Finset.sum_mul, hy_sum, one_mul]

private def twoDims (m n : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => m
  | ⟨1, _⟩ => n

/-- **Von Neumann's Two-Player Zero-Sum Saddle-Point Theorem (1928)** (corollary of Nash 1950):
    Every finite `m × n` zero-sum matrix game `A` (`m, n ≥ 1`) admits a mixed-strategy saddle point
    `(x*, y*)` satisfying `∀ x ∈ Δ^m, ∀ y ∈ Δ^n, xᵀ A y* ≤ (x*)ᵀ A y* ≤ (x*)ᵀ A y`. -/
theorem zero_sum_saddle_point_of_brouwer_simplex {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin m → Fin n → ℝ)
    (hBr : ∀ D, BrouwerSimplexProp D) :
    ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
      (∀ j, 0 ≤ y j) ∧ (∑ j, y j = 1) ∧
      (∀ x' : Fin m → ℝ, (∀ i, 0 ≤ x' i) → ∑ i, x' i = 1 →
        ∑ i, ∑ j, x' i * y j * A i j ≤ ∑ i, ∑ j, x i * y j * A i j) ∧
      (∀ y' : Fin n → ℝ, (∀ j, 0 ≤ y' j) → ∑ j, y' j = 1 →
        ∑ i, ∑ j, x i * y j * A i j ≤ ∑ i, ∑ j, x i * y' j * A i j) := by
  classical
  let G : FiniteGame 2 :=
    { m := twoDims m n
      hm := fun p => by fin_cases p <;> assumption
      u := fun p a => if p = 0 then A (a 0) (a 1) else -A (a 0) (a 1) }
  obtain ⟨prof, hprof, hne⟩ := nash_equilibrium_of_brouwer_simplex G (hBr _)
  let x : Fin m → ℝ := prof 0
  let y : Fin n → ℝ := prof 1
  have hbilin : ∀ (pr : ∀ q : Fin 2, Fin (G.m q) → ℝ),
      expectedPayoff G 0 pr = ∑ i : Fin m, ∑ j : Fin n, pr 0 i * pr 1 j * A i j ∧
      expectedPayoff G 1 pr = -(∑ i : Fin m, ∑ j : Fin n, pr 0 i * pr 1 j * A i j) := by
    intro pr
    let eAct : (Fin m × Fin n) ≃ (∀ q : Fin 2, Fin (G.m q)) :=
      { toFun := fun ⟨i, j⟩ q => match q with | ⟨0, _⟩ => i | ⟨1, _⟩ => j
        invFun := fun a => (a 0, a 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun a => by funext q; fin_cases q <;> rfl }
    have hsum0 : expectedPayoff G 0 pr = ∑ ab : Fin m × Fin n,
        (∏ q : Fin 2, pr q (eAct ab q)) * G.u 0 (eAct ab) :=
      (Fintype.sum_equiv eAct _ _ fun _ => rfl).symm
    have hsum1 : expectedPayoff G 1 pr = ∑ ab : Fin m × Fin n,
        (∏ q : Fin 2, pr q (eAct ab q)) * G.u 1 (eAct ab) :=
      (Fintype.sum_equiv eAct _ _ fun _ => rfl).symm
    constructor
    · rw [hsum0, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_two]; rfl
    · rw [hsum1, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_two]
      change pr 0 i * pr 1 j * (-A i j) = -(pr 0 i * pr 1 j * A i j)
      ring
  have hbase := hbilin prof
  refine ⟨x, y, (hprof 0).1, (hprof 0).2, (hprof 1).1, (hprof 1).2, fun x' hx' hsumx' => ?_, fun y' hy' hsumy' => ?_⟩
  · have hdev := hne 0 x' hx' hsumx'
    have hb' := (hbilin (Function.update prof 0 x')).1
    rw [hb', hbase.1] at hdev
    have hu0 : Function.update prof 0 x' 0 = x' := Function.update_self 0 x' prof
    have hu1 : Function.update prof 0 x' 1 = prof 1 := Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) x' prof
    rw [hu0, hu1] at hdev
    exact hdev
  · have hdev := hne 1 y' hy' hsumy'
    have hb' := (hbilin (Function.update prof 1 y')).2
    rw [hb', hbase.2] at hdev
    have hu0 : Function.update prof 1 y' 0 = prof 0 := Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) y' prof
    have hu1 : Function.update prof 1 y' 1 = y' := Function.update_self 1 y' prof
    rw [hu0, hu1] at hdev
    linarith

end ConvexRetractNash
