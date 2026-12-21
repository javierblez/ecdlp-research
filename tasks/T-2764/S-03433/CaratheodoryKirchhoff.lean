import Mathlib

/-!
# Caratheodory's Convex Hull Theorem (1907) & Kirchhoff Graph Laplacian Spectral PSD Theorem

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `caratheodory_convex_hull_theorem`: Every point `p ∈ convexHull ℝ S` in `ℝ^d` (`Fin d → ℝ`)
   is a convex combination of at most `d + 1` points of `S` (`∃ T : Finset (Fin d → ℝ),
   (T : Set _) ⊆ S ∧ T.card ≤ d + 1 ∧ p ∈ convexHull ℝ (T : Set _)`), proved from scratch via
   strong induction on support cardinality and affine-dependence pivot elimination.
2. `kirchhoff_laplacian_quadratic_form`: For every finite undirected simple graph `G` on `V`,
   its Kirchhoff graph Laplacian `L = D - A` satisfies the exact Dirichlet energy identity
   `2 * (v ⬝ᵥ (L *ᵥ v)) = ∑ u : V, ∑ w : V, if G.Adj u w then (v u - v w)^2 else 0`,
   hence is positive semidefinite (`0 ≤ v ⬝ᵥ (L *ᵥ v)`).
3. `kirchhoff_laplacian_nullspace_characterization`: Every constant vector lies in `ker(L)`,
   and `v ⬝ᵥ (L *ᵥ v) = 0` iff `v` is locally constant across every edge (`∀ u w, G.Adj u w → v u = v w`),
   which in a connected graph forces `v` to be globally constant (zero-eigenvalue multiplicity = 1).
-/

namespace CaratheodoryKirchhoff

open Finset Matrix SimpleGraph

/-! ### Section 1: Caratheodory's Convex Hull Theorem (1907) -/

private lemma caratheodory_reduce (d : ℕ) :
    ∀ (k : ℕ) (T : Finset (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ) (p : Fin d → ℝ),
      T.card = k →
      (∀ x ∈ T, 0 ≤ w x) →
      (∑ x ∈ T, w x = 1) →
      (∑ x ∈ T, w x • x = p) →
      ∃ T' : Finset (Fin d → ℝ),
        T' ⊆ T ∧ T'.card ≤ d + 1 ∧ p ∈ convexHull ℝ (T' : Set (Fin d → ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T w p hTcard hw_nonneg hw_sum hw_eq
    classical
    by_cases hle : T.card ≤ d + 1
    · refine ⟨T, Subset.rfl, hle, ?_⟩
      rw [← hw_eq]
      exact (convex_convexHull ℝ (T : Set (Fin d → ℝ))).sum_mem hw_nonneg hw_sum
        (fun x hx => subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
    · have hgt : d + 1 < T.card := Nat.lt_of_not_le hle
      -- If any vertex has weight 0, drop it immediately
      by_cases hex0 : ∃ x₀ ∈ T, w x₀ = 0
      · obtain ⟨x₀, hx₀T, hwx₀⟩ := hex0
        let T1 := T.erase x₀
        have hT1_card : T1.card < k := by rw [← hTcard]; exact Finset.card_erase_lt_of_mem hx₀T
        have hsum1 : ∑ x ∈ T1, w x = 1 := by
          have h := Finset.add_sum_erase T w hx₀T
          rw [hwx₀, zero_add] at h
          exact h.trans hw_sum
        have heq1 : ∑ x ∈ T1, w x • x = p := by
          have h := Finset.add_sum_erase T (fun x => w x • x) hx₀T
          rw [hwx₀, zero_smul, zero_add] at h
          exact h.trans hw_eq
        obtain ⟨T', hT'sub, hT'card, hT'mem⟩ :=
          ih T1.card hT1_card T1 w p rfl (fun x hx => hw_nonneg x (Finset.mem_of_mem_erase hx))
            hsum1 heq1
        exact ⟨T', Subset.trans hT'sub (Finset.erase_subset x₀ T), hT'card, hT'mem⟩
      · push Not at hex0
        have hw_pos : ∀ x ∈ T, 0 < w x := fun x hx =>
          lt_of_le_of_ne (hw_nonneg x hx) (Ne.symm (hex0 x hx))
        -- Map T into R^{d+1} via x ↦ (x, 1); since |T| > d + 1, they are linearly dependent
        let v : {x : Fin d → ℝ // x ∈ T} → (Fin (d + 1) → ℝ) := fun x j =>
          if h : j.val < d then x.1 ⟨j.val, h⟩ else 1
        have hnot_li : ¬ LinearIndependent ℝ v := by
          intro hli
          have hcard := hli.fintype_card_le_finrank
          simp only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hcard
          omega
        rw [Fintype.not_linearIndependent_iff] at hnot_li
        obtain ⟨c_sub, hcsum, x_nz, hx_nz_ne⟩ := hnot_li
        let c : (Fin d → ℝ) → ℝ := fun x => if h : x ∈ T then c_sub ⟨x, h⟩ else 0
        have hsum_c : ∑ x ∈ T, c x = 0 := by
          have hlast := congrFun hcsum ⟨d, Nat.lt_succ_self d⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
            lt_irrefl, ↓reduceDIte, mul_one] at hlast
          rw [← Finset.sum_coe_sort T c]
          have h2 : (∑ x : {y // y ∈ T}, c x.1) = ∑ x : {y // y ∈ T}, c_sub x :=
            Finset.sum_congr rfl fun x _ => by simp only [c, x.2, ↓reduceDIte]
          rw [h2, hlast]
        have hsum_cx : ∑ x ∈ T, c x • x = 0 := by
          ext j
          have hj := congrFun hcsum ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
            j.isLt, ↓reduceDIte] at hj
          rw [Finset.sum_apply]
          have h1 : (∑ x ∈ T, (c x • x) j) = ∑ x : {y // y ∈ T}, c_sub x * x.1 j := by
            rw [← Finset.sum_coe_sort T (fun y => (c y • y) j)]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [c, x.2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          rw [h1, hj]; rfl
        -- Since sum c = 0 and c is not identically zero on T, some x ∈ T has c x > 0
        let posT : Finset (Fin d → ℝ) := T.filter (fun x => 0 < c x)
        have hposT_ne : posT.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall_le : ∀ x ∈ T, c x ≤ 0 := by
            intro x hx
            have hnot : x ∉ posT := by rw [hempty]; exact Finset.notMem_empty _
            simp only [posT, Finset.mem_filter, hx, true_and] at hnot
            linarith
          have hneg : ∑ x ∈ T, (-c x) = 0 := by rw [Finset.sum_neg_distrib, hsum_c, neg_zero]
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => neg_nonneg.mpr (hall_le x hx))).mp hneg
          have h0 : c x_nz.1 = 0 := by linarith [hall0 x_nz.1 x_nz.2]
          simp only [c, x_nz.2, ↓reduceDIte] at h0
          exact hx_nz_ne h0
        -- Choose pivot x₀ ∈ posT minimizing w x / c x
        obtain ⟨x₀, hx₀_pos, hx₀_min⟩ :=
          Finset.exists_min_image posT (fun x => w x / c x) hposT_ne
        have hx₀T : x₀ ∈ T := (Finset.mem_filter.mp hx₀_pos).1
        have hcx₀_pos : 0 < c x₀ := (Finset.mem_filter.mp hx₀_pos).2
        set t : ℝ := w x₀ / c x₀
        have ht_pos : 0 < t := div_pos (hw_pos x₀ hx₀T) hcx₀_pos
        let w' : (Fin d → ℝ) → ℝ := fun x => w x - t * c x
        have hw'_nonneg : ∀ x ∈ T, 0 ≤ w' x := by
          intro x hx
          dsimp only [w']
          by_cases hcx : 0 < c x
          · have hx_pos : x ∈ posT := Finset.mem_filter.mpr ⟨hx, hcx⟩
            have hle_ratio : t ≤ w x / c x := hx₀_min x hx_pos
            have hmul := (le_div_iff₀ hcx).mp hle_ratio
            linarith
          · have hcx_le : c x ≤ 0 := by linarith
            have hprod : t * c x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hcx_le
            linarith [hw_nonneg x hx]
        have hw'_x0 : w' x₀ = 0 := by
          dsimp only [w', t]
          rw [div_mul_cancel₀ _ (ne_of_gt hcx₀_pos), sub_self]
        have hw'_sum : ∑ x ∈ T, w' x = 1 := by
          dsimp only [w']
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hsum_c, mul_zero, sub_zero]
        have hw'_eq : ∑ x ∈ T, w' x • x = p := by
          have h1 : ∑ x ∈ T, w' x • x = (∑ x ∈ T, w x • x) - t • (∑ x ∈ T, c x • x) := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [w']
            rw [sub_smul, smul_smul]
          rw [h1, hw_eq, hsum_cx, smul_zero, sub_zero]
        -- Drop x₀ from T since w' x₀ = 0
        let T1 := T.erase x₀
        have hT1_card : T1.card < k := by rw [← hTcard]; exact Finset.card_erase_lt_of_mem hx₀T
        have hsum1 : ∑ x ∈ T1, w' x = 1 := by
          have h := Finset.add_sum_erase T w' hx₀T
          rw [hw'_x0, zero_add] at h
          exact h.trans hw'_sum
        have heq1 : ∑ x ∈ T1, w' x • x = p := by
          have h := Finset.add_sum_erase T (fun x => w' x • x) hx₀T
          rw [hw'_x0, zero_smul, zero_add] at h
          exact h.trans hw'_eq
        obtain ⟨T', hT'sub, hT'card, hT'mem⟩ :=
          ih T1.card hT1_card T1 w' p rfl (fun x hx => hw'_nonneg x (Finset.mem_of_mem_erase hx))
            hsum1 heq1
        exact ⟨T', Subset.trans hT'sub (Finset.erase_subset x₀ T), hT'card, hT'mem⟩

/-- **Caratheodory's Convex Hull Theorem (1907)**:
    Every point `p ∈ convexHull ℝ S` in `ℝ^d` lies in the convex hull of some finite subset
    `T ⊆ S` of cardinality at most `d + 1`. -/
theorem caratheodory_convex_hull_theorem (d : ℕ) (S : Set (Fin d → ℝ)) (p : Fin d → ℝ)
    (hp : p ∈ convexHull ℝ S) :
    ∃ T : Finset (Fin d → ℝ),
      (T : Set (Fin d → ℝ)) ⊆ S ∧ T.card ≤ d + 1 ∧ p ∈ convexHull ℝ (T : Set (Fin d → ℝ)) := by
  classical
  rw [_root_.convexHull_eq] at hp
  rcases hp with ⟨ι, s, w, z, hw_nonneg, hw_sum, hz_mem, hp_eq⟩
  -- Collapse duplicate points z i onto T = s.image z
  let T : Finset (Fin d → ℝ) := s.image z
  let wT : (Fin d → ℝ) → ℝ := fun x => ∑ i ∈ s.filter (fun i => z i = x), w i
  have hT_sub : (T : Set (Fin d → ℝ)) ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, hi, rfl⟩
    exact hz_mem i hi
  have hwT_nonneg : ∀ x ∈ T, 0 ≤ wT x := fun x _ =>
    Finset.sum_nonneg fun i hi => hw_nonneg i (Finset.mem_filter.mp hi).1
  have hwT_sum : ∑ x ∈ T, wT x = 1 := by
    have h := Finset.sum_fiberwise_of_maps_to (s := s) (t := T) (g := z) (f := w)
      (fun i hi => Finset.mem_image_of_mem z hi)
    exact h.trans hw_sum
  have hwT_eq : ∑ x ∈ T, wT x • x = p := by
    have h1 : ∑ x ∈ T, wT x • x = ∑ x ∈ T, ∑ i ∈ s.filter (fun i => z i = x), w i • z i := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [wT]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [h1]
    have h2 := Finset.sum_fiberwise_of_maps_to (s := s) (t := T) (g := z) (f := fun i => w i • z i)
      (fun i hi => Finset.mem_image_of_mem z hi)
    have h3 : s.centerMass w z = ∑ i ∈ s, w i • z i := by
      rw [Finset.centerMass, hw_sum, inv_one, one_smul]
    exact h2.trans (h3.symm.trans hp_eq)
  obtain ⟨T', hT'sub, hT'card, hT'mem⟩ :=
    caratheodory_reduce d T.card T wT p rfl hwT_nonneg hwT_sum hwT_eq
  exact ⟨T', Set.Subset.trans (Finset.coe_subset.mpr hT'sub) hT_sub, hT'card, hT'mem⟩

/-! ### Section 2: Kirchhoff Graph Laplacian PSD & Connected Nullspace Theorem -/

/-- The **Kirchhoff Graph Laplacian** `L = D - A` of a finite simple graph `G` over `ℝ`. -/
def kirchhoffLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u w =>
    if u = w then (G.degree u : ℝ) else if G.Adj u w then (-1 : ℝ) else 0

/-- **Kirchhoff Graph Laplacian Dirichlet Energy & PSD Theorem**:
    For every finite simple graph `G` and every real vertex potential `v : V → ℝ`,
    `2 * (v ⬝ᵥ (L *ᵥ v)) = ∑ u, ∑ w, if G.Adj u w then (v u - v w)^2 else 0`,
    so `L` is positive semidefinite (`0 ≤ v ⬝ᵥ (L *ᵥ v)`). -/
theorem kirchhoff_laplacian_quadratic_form {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    2 * dotProduct v ((kirchhoffLaplacian G).mulVec v) =
      (∑ u : V, ∑ w : V, if G.Adj u w then (v u - v w) ^ 2 else 0) ∧
    0 ≤ dotProduct v ((kirchhoffLaplacian G).mulVec v) := by
  have hrow : ∀ u : V, (kirchhoffLaplacian G).mulVec v u =
      ∑ w : V, if G.Adj u w then (v u - v w) else 0 := by
    intro u
    simp only [Matrix.mulVec, dotProduct, kirchhoffLaplacian, Matrix.of_apply]
    have hsplit : (∑ w : V, (if u = w then (G.degree u : ℝ) else if G.Adj u w then -1 else 0) * v w) =
        (G.degree u : ℝ) * v u - ∑ w : V, if G.Adj u w then v w else 0 := by
      have h1 : (∑ w : V, (if u = w then (G.degree u : ℝ) else if G.Adj u w then -1 else 0) * v w) =
          (∑ w : V, if u = w then (G.degree u : ℝ) * v w else 0) +
          (∑ w : V, if G.Adj u w then (-v w) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases huw : u = w
        · subst huw
          have hnot : ¬ G.Adj u u := fun h => G.ne_of_adj h rfl
          simp only [hnot, ↓reduceIte, add_zero]
        · simp only [huw, ↓reduceIte, zero_add]
          split_ifs <;> ring
      rw [h1]
      have hdiag : (∑ w : V, if u = w then (G.degree u : ℝ) * v w else 0) = (G.degree u : ℝ) * v u := by
        simp
      have hoff : (∑ w : V, if G.Adj u w then (-v w) else 0) = -(∑ w : V, if G.Adj u w then v w else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
      rw [hdiag, hoff, sub_eq_add_neg]
    have hdeg_sum : (G.degree u : ℝ) * v u = ∑ w : V, if G.Adj u w then v u else 0 := by
      rw [← G.card_neighborFinset_eq_degree u]
      have hcard : (G.neighborFinset u).card = ∑ w : V, if G.Adj u w then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext w; simp [G.mem_neighborFinset]
      have hcardR : ((G.neighborFinset u).card : ℝ) = ∑ w : V, if G.Adj u w then (1 : ℝ) else 0 := by
        rw [hcard]; push_cast; refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
      rw [hcardR, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [hsplit, hdeg_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  have hquad : dotProduct v ((kirchhoffLaplacian G).mulVec v) =
      ∑ u : V, ∑ w : V, if G.Adj u w then v u * (v u - v w) else 0 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hrow u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  have hswap : (∑ u : V, ∑ w : V, if G.Adj u w then v u * (v u - v w) else 0) =
      ∑ u : V, ∑ w : V, if G.Adj u w then v w * (v w - v u) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases hadj : G.Adj u w
    · simp only [hadj, hadj.symm, ↓reduceIte]
    · have hnot : ¬ G.Adj w u := fun h => hadj h.symm
      simp only [hadj, hnot, ↓reduceIte]
  have hid : 2 * dotProduct v ((kirchhoffLaplacian G).mulVec v) =
      ∑ u : V, ∑ w : V, if G.Adj u w then (v u - v w) ^ 2 else 0 := by
    calc
      2 * dotProduct v ((kirchhoffLaplacian G).mulVec v)
          = dotProduct v ((kirchhoffLaplacian G).mulVec v) +
              dotProduct v ((kirchhoffLaplacian G).mulVec v) := by ring
      _ = (∑ u : V, ∑ w : V, if G.Adj u w then v u * (v u - v w) else 0) +
            (∑ u : V, ∑ w : V, if G.Adj u w then v w * (v w - v u) else 0) := by
              rw [hquad, ← hswap]
      _ = ∑ u : V, ∑ w : V, if G.Adj u w then (v u - v w) ^ 2 else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  have hnonneg : 0 ≤ ∑ u : V, ∑ w : V, if G.Adj u w then (v u - v w) ^ 2 else 0 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  exact ⟨hid, by linarith⟩

/-- **Kirchhoff Graph Laplacian Nullspace Characterization**:
    1. Every constant vector `fun _ => c` lies in `ker(L)`.
    2. `v ⬝ᵥ (L *ᵥ v) = 0` iff `v` is constant across every edge (`∀ u w, G.Adj u w → v u = v w`).
    3. If `G` is connected and `L *ᵥ v = 0`, then `v` is globally constant (`∀ u w, v u = v w`). -/
theorem kirchhoff_laplacian_nullspace_characterization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ c : ℝ, (kirchhoffLaplacian G).mulVec (fun _ => c) = 0) ∧
    (∀ v : V → ℝ, dotProduct v ((kirchhoffLaplacian G).mulVec v) = 0 ↔
      ∀ u w : V, G.Adj u w → v u = v w) ∧
    (G.Connected → ∀ v : V → ℝ, (kirchhoffLaplacian G).mulVec v = 0 → ∀ u w : V, v u = v w) := by
  have hiff : ∀ v : V → ℝ, dotProduct v ((kirchhoffLaplacian G).mulVec v) = 0 ↔
      ∀ u w : V, G.Adj u w → v u = v w := by
    intro v
    have hid := (kirchhoff_laplacian_quadratic_form G v).1
    constructor
    · intro hzero u w hadj
      have hsum0 : (∑ a : V, ∑ b : V, if G.Adj a b then (v a - v b) ^ 2 else 0) = 0 := by linarith
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => by split_ifs; exact sq_nonneg _; exact le_rfl)).mp hsum0 u (Finset.mem_univ u)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
        split_ifs; exact sq_nonneg _; exact le_rfl)).mp h1 w (Finset.mem_univ w)
      simp only [hadj, ↓reduceIte] at h2
      have hdiff : v u - v w = 0 := sq_eq_zero_iff.mp h2
      linarith
    · intro hconst
      have hsum0 : (∑ a : V, ∑ b : V, if G.Adj a b then (v a - v b) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hadj
        · rw [hconst a b hadj, sub_self, zero_pow two_ne_zero]
        · rfl
      linarith
  have hconst_ker : ∀ c : ℝ, (kirchhoffLaplacian G).mulVec (fun _ => c) = 0 := by
    intro c
    ext u
    simp only [Matrix.mulVec, dotProduct, kirchhoffLaplacian, Matrix.of_apply, Pi.zero_apply]
    have h1 : (∑ w : V, (if u = w then (G.degree u : ℝ) else if G.Adj u w then -1 else 0) * c) =
        (G.degree u : ℝ) * c - (∑ w : V, if G.Adj u w then (1 : ℝ) else 0) * c := by
      rw [Finset.sum_mul]
      have h2 : (∑ w : V, (if u = w then (G.degree u : ℝ) else if G.Adj u w then -1 else 0) * c) =
          (∑ w : V, if u = w then (G.degree u : ℝ) * c else 0) +
          (∑ w : V, if G.Adj u w then (-c) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases huw : u = w
        · subst huw
          have hnot : ¬ G.Adj u u := fun h => G.ne_of_adj h rfl
          simp only [hnot, ↓reduceIte, add_zero]
        · simp only [huw, ↓reduceIte, zero_add]
          split_ifs <;> ring
      rw [h2]
      have hdiag : (∑ w : V, if u = w then (G.degree u : ℝ) * c else 0) = (G.degree u : ℝ) * c := by simp
      have hoff : (∑ w : V, if G.Adj u w then (-c) else 0) = -(∑ w : V, (if G.Adj u w then (1 : ℝ) else 0) * c) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
      rw [hdiag, hoff, sub_eq_add_neg]
    rw [h1]
    have hdeg : (G.degree u : ℝ) = ∑ w : V, if G.Adj u w then (1 : ℝ) else 0 := by
      rw [← G.card_neighborFinset_eq_degree u]
      have hcard : (G.neighborFinset u).card = ∑ w : V, if G.Adj u w then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext w; simp [G.mem_neighborFinset]
      rw [hcard]; push_cast; refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    rw [hdeg, sub_self]
  refine ⟨hconst_ker, hiff, ?_⟩
  intro hconn v hv0 u w
  have hedge : ∀ a b : V, G.Adj a b → v a = v b := (hiff v).mp (by rw [hv0, dotProduct_zero])
  have hreach : G.Reachable u w := hconn u w
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih => exact (hedge a b hab).trans ih

end CaratheodoryKirchhoff
