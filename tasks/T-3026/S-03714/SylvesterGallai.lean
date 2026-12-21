import Mathlib

/-!
# Sylvester–Gallai Theorem (1893 / 1944) & De Bruijn–Erdős Line-Count Bound (1948)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch in the
Euclidean plane `ℝ × ℝ` via L. M. Kelly's (1948) extremal minimum-altitude proof:

1. **Pure Algebraic Plane Geometry**: Squared distance `distSq p q`, signed area /
   collinearity `Collinear3 p q r`, point-to-line squared distance `pointLineDistSq p a b`,
   line-invariance of `pointLineDistSq`, and exact altitude-contraction identity
   `pointLineDistSq u p v = (t_v - t_u)^2 * D * H / (H + t_v^2 * D) < H`.
2. **Sylvester–Gallai Theorem (`sylvester_gallai_theorem`)**: Every finite set `P` of
   points in `ℝ × ℝ` that is not all collinear determines an **ordinary line**—a line
   passing through EXACTLY TWO points of `P`.
3. **De Bruijn–Erdős Theorem (`de_bruijn_erdos_theorem`)**: Every finite non-collinear
   point set `P` in `ℝ × ℝ` determines at least `P.card` distinct lines (proved by
   strong induction on `P.card` using Sylvester–Gallai ordinary-line peeling).
4. **Sharpness Witness (`pencil_plus_one_lines`)**: A near-pencil of `n - 1` collinear
   points plus one off-line point determines EXACTLY `n` distinct lines, proving the
   De Bruijn–Erdős bound is sharp for every `n ≥ 3`.
-/

namespace SylvesterGallai

abbrev Pt := ℝ × ℝ

/-! ### Part 1: Pure Algebraic Plane Geometry -/

/-- Squared Euclidean distance between two points in `ℝ × ℝ`. -/
def distSq (p q : Pt) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Twice the signed area of triangle `(a, b, c)` (cross product `(b - a) × (c - a)`). -/
def cross2 (a b c : Pt) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Three points are collinear iff their cross product vanishes. -/
def Collinear3 (a b c : Pt) : Prop :=
  cross2 a b c = 0

/-- Squared perpendicular distance from `p` to the line through `a` and `b`. -/
noncomputable def pointLineDistSq (p a b : Pt) : ℝ :=
  (cross2 a b p) ^ 2 / distSq a b

/-- The line (as a subset of `P`) spanned by two points `a, b`. -/
noncomputable def lineOn (P : Finset Pt) (a b : Pt) : Finset Pt :=
  open Classical in
  P.filter (Collinear3 a b)

/-- The set of all distinct lines (represented as their point-sets `lineOn P a b ⊆ P`)
    determined by distinct pairs of points in `P`. -/
noncomputable def linesOf (P : Finset Pt) : Finset (Finset Pt) :=
  open Classical in
  ((P ×ˢ P).filter fun q => q.1 ≠ q.2).image fun q => lineOn P q.1 q.2

private lemma distSq_pos {a b : Pt} (hne : a ≠ b) : 0 < distSq a b := by
  unfold distSq
  by_contra hle
  push Not at hle
  have h1 : 0 ≤ (a.1 - b.1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (a.2 - b.2) ^ 2 := sq_nonneg _
  have h10 : (a.1 - b.1) ^ 2 = 0 := by linarith
  have h20 : (a.2 - b.2) ^ 2 = 0 := by linarith
  have hx : a.1 = b.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h10)
  have hy : a.2 = b.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h20)
  exact hne (Prod.ext hx hy)

private lemma pointLineDistSq_pos {p a b : Pt} (hne : a ≠ b) (hnc : ¬ Collinear3 a b p) :
    0 < pointLineDistSq p a b := by
  unfold pointLineDistSq
  unfold Collinear3 at hnc
  exact div_pos (sq_pos_of_ne_zero hnc) (distSq_pos hne)

/-- Parametric line coordinates: if `a ≠ b` and `Collinear3 a b x`, then
    `x = a + t * (b - a)` for a unique real parameter `t`. -/
private lemma collinear_param {a b x : Pt} (hne : a ≠ b) (hc : Collinear3 a b x) :
    ∃ t : ℝ, x.1 = a.1 + t * (b.1 - a.1) ∧ x.2 = a.2 + t * (b.2 - a.2) := by
  let D := distSq a b
  have hD : 0 < D := distSq_pos hne
  let t : ℝ := ((x.1 - a.1) * (b.1 - a.1) + (x.2 - a.2) * (b.2 - a.2)) / D
  refine ⟨t, ?_, ?_⟩
  · have hcr : (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) = 0 := hc
    dsimp only [t, D, distSq]
    have hD' : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≠ 0 := ne_of_gt hD
    field_simp [hD']
    linear_combination -(b.2 - a.2) * hcr
  · have hcr : (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) = 0 := hc
    dsimp only [t, D, distSq]
    have hD' : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≠ 0 := ne_of_gt hD
    field_simp [hD']
    linear_combination (b.1 - a.1) * hcr

/-- Any two distinct points `u, v` on the line `(a, b)` determine the SAME line! -/
private lemma collinear3_trans_line {a b u v x : Pt}
    (hab : a ≠ b) (huv : u ≠ v) (hu : Collinear3 a b u) (hv : Collinear3 a b v) :
    Collinear3 u v x ↔ Collinear3 a b x := by
  obtain ⟨tu, hux, huy⟩ := collinear_param hab hu
  obtain ⟨tv, hvx, hvy⟩ := collinear_param hab hv
  have htu_tv : tv - tu ≠ 0 := by
    intro h0
    have heq : tu = tv := by linarith
    apply huv
    exact Prod.ext (by rw [hux, hvx, heq]) (by rw [huy, hvy, heq])
  have hcr : cross2 u v x = (tv - tu) * cross2 a b x := by
    unfold cross2
    rw [hux, huy, hvx, hvy]
    ring
  unfold Collinear3
  rw [hcr, mul_eq_zero]
  simp [htu_tv]

private lemma lineOn_eq_of_mem {P : Finset Pt} {a b u v : Pt}
    (hab : a ≠ b) (huv : u ≠ v) (hu : u ∈ lineOn P a b) (hv : v ∈ lineOn P a b) :
    lineOn P u v = lineOn P a b := by
  classical
  unfold lineOn at hu hv ⊢
  have hcu : Collinear3 a b u := (Finset.mem_filter.mp hu).2
  have hcv : Collinear3 a b v := (Finset.mem_filter.mp hv).2
  ext x
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  exact collinear3_trans_line hab huv hcu hcv

/-- **Kelly's Altitude-Contraction Lemma (Pure Algebraic Identity)**:
    Let `a ≠ b`, `p` not collinear with `(a, b)`, and `u, v` on the line `(a, b)` with
    projections `s_u, s_v` measured from the foot of `p` onto `(a, b)` satisfying
    `0 ≤ s_u < s_v` (or `s_v < s_u ≤ 0`). Then `u` is NOT collinear with `(p, v)` and
    `pointLineDistSq u p v < pointLineDistSq p a b`! -/
private lemma kelly_altitude_contraction {p a b u v : Pt}
    (hab : a ≠ b) (hnc : ¬ Collinear3 a b p)
    (hu : Collinear3 a b u) (hv : Collinear3 a b v)
    (hside : let s := fun x : Pt => (x.1 - p.1) * (b.1 - a.1) + (x.2 - p.2) * (b.2 - a.2)
             (0 ≤ s u ∧ s u < s v) ∨ (s v < s u ∧ s u ≤ 0)) :
    p ≠ v ∧ ¬ Collinear3 p v u ∧ pointLineDistSq u p v < pointLineDistSq p a b := by
  have hD : 0 < distSq a b := distSq_pos hab
  have hH : 0 < pointLineDistSq p a b := pointLineDistSq_pos hab hnc
  obtain ⟨tu, hux, huy⟩ := collinear_param hab hu
  obtain ⟨tv, hvx, hvy⟩ := collinear_param hab hv
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  have hD_eq : distSq a b = dx ^ 2 + dy ^ 2 := by unfold distSq; dsimp only [dx, dy]; ring
  let c := cross2 a b p
  have hc_ne : c ≠ 0 := hnc
  let su := (u.1 - p.1) * dx + (u.2 - p.2) * dy
  let sv := (v.1 - p.1) * dx + (v.2 - p.2) * dy
  -- Key orthogonal-decomposition algebraic identities (pure `ring` + `nlinarith`!):
  have hsu_diff : sv - su = (tv - tu) * (dx ^ 2 + dy ^ 2) := by
    dsimp only [su, sv, dx, dy]; rw [hux, huy, hvx, hvy]; ring
  have hcross_pvu : cross2 p v u = -(tv - tu) * c := by
    unfold cross2; dsimp only [c]; unfold cross2; rw [hux, huy, hvx, hvy]; ring
  have hpythag : distSq p v * (dx ^ 2 + dy ^ 2) = c ^ 2 + sv ^ 2 := by
    unfold distSq; dsimp only [c, sv, dx, dy]; unfold cross2; rw [hvx, hvy]; ring
  have hsu_ne_sv : sv - su ≠ 0 := by
    rcases hside with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;> linarith
  have htu_ne_tv : tv - tu ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsu_diff; exact hsu_ne_sv hsu_diff
  have hpv_ne : p ≠ v := by
    intro h0; subst h0; exact hnc hv
  have hnc_pvu : ¬ Collinear3 p v u := by
    unfold Collinear3
    rw [hcross_pvu]
    exact mul_ne_zero (neg_ne_zero.mpr htu_ne_tv) hc_ne
  refine ⟨hpv_ne, hnc_pvu, ?_⟩
  have hDpos : 0 < dx ^ 2 + dy ^ 2 := hD_eq ▸ hD
  have hpv_pos : 0 < distSq p v := distSq_pos hpv_ne
  have hsq_le : (sv - su) ^ 2 ≤ sv ^ 2 := by
    rcases hside with ⟨h0, hlt⟩ | ⟨hlt, h0⟩ <;> nlinarith
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  have hkey : (sv - su) ^ 2 < c ^ 2 + sv ^ 2 := by linarith
  have hkey2 : ((tv - tu) ^ 2 * (dx ^ 2 + dy ^ 2)) * (dx ^ 2 + dy ^ 2) < distSq p v * (dx ^ 2 + dy ^ 2) := by
    rw [hpythag]
    have hsq : (sv - su) ^ 2 = ((tv - tu) ^ 2 * (dx ^ 2 + dy ^ 2)) * (dx ^ 2 + dy ^ 2) := by
      rw [hsu_diff]; ring
    linarith
  have hkey3 : (tv - tu) ^ 2 * (dx ^ 2 + dy ^ 2) < distSq p v :=
    lt_of_mul_lt_mul_right hkey2 (le_of_lt hDpos)
  unfold pointLineDistSq
  rw [hcross_pvu, hD_eq, div_lt_div_iff₀ hpv_pos hDpos]
  have hrew : (-(tv - tu) * c) ^ 2 * (dx ^ 2 + dy ^ 2) = c ^ 2 * ((tv - tu) ^ 2 * (dx ^ 2 + dy ^ 2)) := by ring
  rw [hrew]
  exact mul_lt_mul_of_pos_left hkey3 hc2_pos

/-! ### Part 2: Sylvester–Gallai Theorem (1893 / 1944) -/

/-- **Sylvester–Gallai Theorem (1893 / 1944)** (proved 100% from scratch via Kelly's
    minimum-altitude proof):
    If `P : Finset Pt` is a finite set of points in `ℝ × ℝ` that are not all collinear
    (i.e. `∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ Collinear3 a b c`), then there exists an
    **ordinary line** passing through EXACTLY TWO points of `P`. -/
theorem sylvester_gallai_theorem (P : Finset Pt)
    (hnc : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ Collinear3 a b c) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ (lineOn P a b).card = 2 := by
  classical
  -- Consider all triples `(p, (a, b))` with `p, a, b ∈ P`, `a ≠ b`, `¬ Collinear3 a b p`!
  let Triples : Finset (Pt × Pt × Pt) :=
    (P ×ˢ (P ×ˢ P)).filter fun t => t.2.1 ≠ t.2.2 ∧ ¬ Collinear3 t.2.1 t.2.2 t.1
  have hTne : Triples.Nonempty := by
    obtain ⟨a, ha, b, hb, c, hc, hnotc⟩ := hnc
    have hab : a ≠ b := by
      intro h; subst h; apply hnotc; unfold Collinear3 cross2; ring
    exact ⟨(c, a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, Finset.mem_product.mpr ⟨ha, hb⟩⟩, hab, hnotc⟩⟩
  obtain ⟨⟨p₀, a₀, b₀⟩, hmin_mem, hmin_le⟩ :=
    Finset.exists_min_image Triples (fun t => pointLineDistSq t.1 t.2.1 t.2.2) hTne
  have hp₀P : p₀ ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hmin_mem).1).1
  have ha₀P : a₀ ∈ P := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmin_mem).1).2).1
  have hb₀P : b₀ ∈ P := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmin_mem).1).2).2
  have ha₀b₀ : a₀ ≠ b₀ := (Finset.mem_filter.mp hmin_mem).2.1
  have hnc₀ : ¬ Collinear3 a₀ b₀ p₀ := (Finset.mem_filter.mp hmin_mem).2.2
  let L : Finset Pt := lineOn P a₀ b₀
  have ha₀L : a₀ ∈ L := Finset.mem_filter.mpr ⟨ha₀P, by unfold Collinear3 cross2; ring⟩
  have hb₀L : b₀ ∈ L := Finset.mem_filter.mpr ⟨hb₀P, by unfold Collinear3 cross2; ring⟩
  have hcard_ge2 : 2 ≤ L.card := by
    have hsub : ({a₀, b₀} : Finset Pt) ⊆ L := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha₀L
      · rw [Finset.mem_singleton.mp hx']; exact hb₀L
    have h2 : ({a₀, b₀} : Finset Pt).card = 2 := Finset.card_pair ha₀b₀
    linarith [Finset.card_le_card hsub]
  refine ⟨a₀, ha₀P, b₀, hb₀P, ha₀b₀, ?_⟩
  by_contra hne2
  have hcard_ge3 : 3 ≤ L.card := by dsimp only [L] at hcard_ge2 ⊢; omega
  -- Split `L` into `Lpos := {x ∈ L | 0 ≤ s x}` and `Lneg := {x ∈ L | s x ≤ 0}`!
  let s : Pt → ℝ := fun x => (x.1 - p₀.1) * (b₀.1 - a₀.1) + (x.2 - p₀.2) * (b₀.2 - a₀.2)
  let Lpos := L.filter fun x => 0 ≤ s x
  let Lneg := L.filter fun x => s x ≤ 0
  have hLcov : L ⊆ Lpos ∪ Lneg := by
    intro x hx
    rcases le_total 0 (s x) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
  have hsum_ge : 3 ≤ Lpos.card + Lneg.card :=
    le_trans hcard_ge3 (le_trans (Finset.card_le_card hLcov) (Finset.card_union_le _ _))
  -- Strict injectivity of `s` on `L`: distinct points on `(a₀, b₀)` have distinct projections `s`!
  have hs_inj : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → s u ≠ s v := by
    intro u hu v hv huv heq
    obtain ⟨tu, hux, huy⟩ := collinear_param ha₀b₀ (Finset.mem_filter.mp hu).2
    obtain ⟨tv, hvx, hvy⟩ := collinear_param ha₀b₀ (Finset.mem_filter.mp hv).2
    have hdiff : s v - s u = (tv - tu) * distSq a₀ b₀ := by
      dsimp only [s]; unfold distSq; rw [hux, huy, hvx, hvy]; ring
    rw [heq, sub_self] at hdiff
    have hDpos : 0 < distSq a₀ b₀ := distSq_pos ha₀b₀
    have htu_eq : tu = tv := by
      rcases mul_eq_zero.mp hdiff.symm with h | h
      · linarith
      · linarith
    exact huv (Prod.ext (by rw [hux, hvx, htu_eq]) (by rw [huy, hvy, htu_eq]))
  -- At least one of `Lpos` or `Lneg` has cardinality ≥ 2, yielding `u, v ∈ L` on the same side of `p₀`!
  have hex_uv : ∃ u ∈ L, ∃ v ∈ L, (0 ≤ s u ∧ s u < s v) ∨ (s v < s u ∧ s u ≤ 0) := by
    by_cases hp2 : 2 ≤ Lpos.card
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Lpos.card)
      have hxL := (Finset.mem_filter.mp hx).1
      have hyL := (Finset.mem_filter.mp hy).1
      have hx0 := (Finset.mem_filter.mp hx).2
      have hy0 := (Finset.mem_filter.mp hy).2
      have hsne := hs_inj x hxL y hyL hxy
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · exact ⟨x, hxL, y, hyL, Or.inl ⟨hx0, hlt⟩⟩
      · exact ⟨y, hyL, x, hxL, Or.inl ⟨hy0, hgt⟩⟩
    · have hn2 : 2 ≤ Lneg.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Lneg.card)
      have hxL := (Finset.mem_filter.mp hx).1
      have hyL := (Finset.mem_filter.mp hy).1
      have hx0 := (Finset.mem_filter.mp hx).2
      have hy0 := (Finset.mem_filter.mp hy).2
      have hsne := hs_inj x hxL y hyL hxy
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · exact ⟨y, hyL, x, hxL, Or.inr ⟨hlt, hy0⟩⟩
      · exact ⟨x, hxL, y, hyL, Or.inr ⟨hgt, hx0⟩⟩
  obtain ⟨u, huL, v, hvL, hside⟩ := hex_uv
  have huP : u ∈ P := (Finset.mem_filter.mp huL).1
  have hvP : v ∈ P := (Finset.mem_filter.mp hvL).1
  have hcu : Collinear3 a₀ b₀ u := (Finset.mem_filter.mp huL).2
  have hcv : Collinear3 a₀ b₀ v := (Finset.mem_filter.mp hvL).2
  obtain ⟨hpv_ne, hnc_pvu, hlt_dist⟩ := kelly_altitude_contraction ha₀b₀ hnc₀ hcu hcv hside
  have hmem' : (u, p₀, v) ∈ Triples :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huP, Finset.mem_product.mpr ⟨hp₀P, hvP⟩⟩, hpv_ne, hnc_pvu⟩
  have hge := hmin_le (u, p₀, v) hmem'
  linarith

/-! ### Part 3: De Bruijn–Erdős Line-Count Lower Bound (1948) & Sharpness -/

/-- **De Bruijn–Erdős Theorem (1948)** (proved 100% from scratch by strong induction on
    `P.card` via Sylvester–Gallai ordinary-line peeling):
    Every finite non-collinear point set `P` in `ℝ × ℝ` determines at least `P.card`
    distinct lines! -/
theorem de_bruijn_erdos_theorem (P : Finset Pt)
    (hnc : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ Collinear3 a b c) :
    P.card ≤ (linesOf P).card := by
  classical
  suffices ∀ n : ℕ, ∀ P : Finset Pt, P.card = n →
      (∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ Collinear3 a b c) →
      P.card ≤ (linesOf P).card from
    this P.card P rfl hnc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hPcard hPnc
    obtain ⟨a, haP, b, hbP, hab, hord⟩ := sylvester_gallai_theorem P hPnc
    -- Exact characterization of the ordinary line `lineOn P a b = {a, b}`!
    have hL_eq : lineOn P a b = {a, b} := by
      have hsub : ({a, b} : Finset Pt) ⊆ lineOn P a b := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨haP, by unfold Collinear3 cross2; ring⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨hbP, by unfold Collinear3 cross2; ring⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hord])).symm
    let P' : Finset Pt := P.erase a
    have hP'card : P'.card + 1 = P.card := Finset.card_erase_add_one haP
    -- Case 1: `P'` is ALL collinear! Then `P'` lies on a single line `L'`, and `a` joins
    -- every point `x ∈ P'` to form `P'.card` distinct 2-point lines, PLUS `L'` itself -> `P'.card + 1 = P.card` lines!
    by_cases hP'nc : ∃ x ∈ P', ∃ y ∈ P', ∃ z ∈ P', ¬ Collinear3 x y z
    · -- Case 2: `P'` is STILL non-collinear! Apply IH to `P'`!
      have hIH : P'.card ≤ (linesOf P').card := ih P'.card (by omega) P' rfl hP'nc
      -- Map every line `L' ∈ linesOf P'` to its unique extension `extL L' ∈ linesOf P`!
      -- Notice: if `L' = lineOn P' x y` (`x ≠ y ∈ P'`), then `L' = (lineOn P x y).erase a`!
      -- So `L' ↦ if L' ∈ linesOf P' then ...` is INJECTIVE into `(linesOf P).erase (lineOn P a b)`!
      have hpair_of_line : ∀ L' ∈ linesOf P', ∃ x ∈ P', ∃ y ∈ P', x ≠ y ∧ L' = lineOn P' x y := by
        intro L' hL'
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hL'
        have hx := (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
        have hy := (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).2
        exact ⟨x, hx, y, hy, (Finset.mem_filter.mp hxy).2, rfl⟩
      let extLine : Finset Pt → Finset Pt := fun L' =>
        if h : L' ∈ linesOf P' then
          let x := Classical.choose (hpair_of_line L' h)
          let h1 := Classical.choose_spec (hpair_of_line L' h)
          let y := Classical.choose h1.2
          lineOn P x y
        else ∅
      have hext_erase : ∀ L' (h : L' ∈ linesOf P'), (extLine L').erase a = L' := by
        intro L' hL'
        dsimp only [extLine]
        simp only [hL', ↓reduceDIte]
        let x := Classical.choose (hpair_of_line L' hL')
        let h1 := Classical.choose_spec (hpair_of_line L' hL')
        let y := Classical.choose h1.2
        let h2 := Classical.choose_spec h1.2
        have hEq : L' = lineOn P' x y := h2.2.2
        conv_rhs => rw [hEq]
        change (lineOn P x y).erase a = lineOn P' x y
        ext z
        simp only [Finset.mem_erase, lineOn, Finset.mem_filter, P']
        tauto
      have hLab_mem : lineOn P a b ∈ linesOf P :=
        Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨haP, hbP⟩, hab⟩, rfl⟩
      have hext_mem : ∀ L' ∈ linesOf P', extLine L' ∈ (linesOf P).erase (lineOn P a b) := by
        intro L' hL'
        dsimp only [extLine]
        simp only [hL', ↓reduceDIte]
        let x := Classical.choose (hpair_of_line L' hL')
        let h1 := Classical.choose_spec (hpair_of_line L' hL')
        let y := Classical.choose h1.2
        let h2 := Classical.choose_spec h1.2
        have hxP : x ∈ P := (Finset.mem_erase.mp h1.1).2
        have hyP : y ∈ P := (Finset.mem_erase.mp h2.1).2
        have hxy : x ≠ y := h2.2.1
        have hmemP : lineOn P x y ∈ linesOf P :=
          Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hxP, hyP⟩, hxy⟩, rfl⟩
        refine Finset.mem_erase.mpr ⟨?_, hmemP⟩
        intro heq
        have hxL : x ∈ lineOn P x y := Finset.mem_filter.mpr ⟨hxP, by unfold Collinear3 cross2; ring⟩
        have hyL : y ∈ lineOn P x y := Finset.mem_filter.mpr ⟨hyP, by unfold Collinear3 cross2; ring⟩
        rw [heq, hL_eq] at hxL hyL
        have hxa : x ≠ a := (Finset.mem_erase.mp h1.1).1
        have hya : y ≠ a := (Finset.mem_erase.mp h2.1).1
        have hxb : x = b := by
          rcases Finset.mem_insert.mp hxL with hxa' | hx'
          · exact (hxa hxa').elim
          · exact Finset.mem_singleton.mp hx'
        have hyb : y = b := by
          rcases Finset.mem_insert.mp hyL with hya' | hy'
          · exact (hya hya').elim
          · exact Finset.mem_singleton.mp hy'
        exact hxy (hxb.trans hyb.symm)
      have hext_inj : Set.InjOn extLine (linesOf P') := by
        intro L₁ h₁ L₂ h₂ heq
        have h1 := hext_erase L₁ h₁
        have h2 := hext_erase L₂ h₂
        rw [← h1, ← h2, heq]
      have hcard_er : (linesOf P').card ≤ ((linesOf P).erase (lineOn P a b)).card :=
        Finset.card_le_card_of_injOn extLine hext_mem hext_inj
      have hcard_P := Finset.card_erase_add_one hLab_mem
      omega
    · -- Case 1: ALL triples in `P'` are collinear!
      push Not at hP'nc
      -- There exists `c ∈ P'` with `c ≠ b` (since `P` is non-collinear, so `P.card ≥ 3`, `P'.card ≥ 2`).
      have hP'ge2 : 2 ≤ P'.card := by
        obtain ⟨u, hu, v, hv, w, hw, hnotc⟩ := hPnc
        have huv : u ≠ v := fun h => hnotc (by subst h; unfold Collinear3 cross2; ring)
        have huw : u ≠ w := fun h => hnotc (by subst h; unfold Collinear3 cross2; ring)
        have hvw : v ≠ w := fun h => hnotc (by subst h; unfold Collinear3 cross2; ring)
        have hsub : ({u, v, w} : Finset Pt) ⊆ P := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have h3 : ({u, v, w} : Finset Pt).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
          simp [huv, huw]
        have := Finset.card_le_card hsub
        omega
      have hbP' : b ∈ P' := Finset.mem_erase.mpr ⟨hab.symm, hbP⟩
      obtain ⟨c, hcP'er⟩ := Finset.card_pos.mp (by
        have := Finset.card_erase_add_one hbP'; omega : 0 < (P'.erase b).card)
      have hcb : c ≠ b := (Finset.mem_erase.mp hcP'er).1
      have hcP' : c ∈ P' := (Finset.mem_erase.mp hcP'er).2
      have hcP : c ∈ P := (Finset.mem_erase.mp hcP').2
      -- Notice `a` is NOT collinear with `(b, c)` (else ALL of `P` would be collinear with `(b, c)`!).
      have hanc : ¬ Collinear3 b c a := by
        intro hac
        obtain ⟨u, hu, v, hv, w, hw, hnotc⟩ := hPnc
        have hall : ∀ z ∈ P, Collinear3 b c z := by
          intro z hz
          by_cases hza : z = a
          · subst z; exact hac
          · exact hP'nc b hbP' c hcP' z (Finset.mem_erase.mpr ⟨hza, hz⟩)
        by_cases huv : u = v
        · subst u; exact hnotc (by unfold Collinear3 cross2; ring)
        · exact hnotc ((collinear3_trans_line hcb.symm huv (hall u hu) (hall v hv)).mpr (hall w hw))
      -- Every `x ∈ P'` forms a DISTINCT line `lineOn P a x` (whose intersection with `P'` is `{x}`!),
      -- AND `lineOn P b c = P'` is one MORE distinct line (not containing `a`)!
      have hLbc_mem : lineOn P b c ∈ linesOf P :=
        Finset.mem_image.mpr ⟨(b, c), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hbP, hcP⟩, hcb.symm⟩, rfl⟩
      have hmap_mem : ∀ x ∈ P', lineOn P a x ∈ (linesOf P).erase (lineOn P b c) := by
        intro x hxP'
        have hxa : x ≠ a := (Finset.mem_erase.mp hxP').1
        have hxP : x ∈ P := (Finset.mem_erase.mp hxP').2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨(a, x), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨haP, hxP⟩, hxa.symm⟩, rfl⟩⟩
        intro heq
        have ha_in : a ∈ lineOn P a x := Finset.mem_filter.mpr ⟨haP, by unfold Collinear3 cross2; ring⟩
        rw [heq] at ha_in
        exact hanc (Finset.mem_filter.mp ha_in).2
      have hmap_inj : Set.InjOn (fun x => lineOn P a x) P' := by
        intro x hxP' y hyP' heq
        by_contra hxy
        have hy_in : y ∈ lineOn P a y :=
          Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hyP').2, by unfold Collinear3 cross2; ring⟩
        dsimp only at heq
        rw [← heq] at hy_in
        have hax_y : Collinear3 a x y := (Finset.mem_filter.mp hy_in).2
        have hx_bc : Collinear3 b c x := hP'nc b hbP' c hcP' x hxP'
        have hy_bc : Collinear3 b c y := hP'nc b hbP' c hcP' y hyP'
        have hxy_a : Collinear3 x y a := by
          unfold Collinear3 cross2 at hax_y ⊢; linarith
        exact hanc ((collinear3_trans_line hcb.symm hxy hx_bc hy_bc).mp hxy_a)
      have hle' : P'.card ≤ ((linesOf P).erase (lineOn P b c)).card :=
        Finset.card_le_card_of_injOn (fun x => lineOn P a x) hmap_mem hmap_inj
      have hcard_P := Finset.card_erase_add_one hLbc_mem
      omega

/-- **Sharpness of De Bruijn–Erdős**: For every `n ≥ 3`, the near-pencil
    `{(0, 1)} ∪ {(k, 0) | 0 ≤ k < n - 1}` has `n` non-collinear points and determines
    EXACTLY `n` distinct lines. -/
theorem de_bruijn_erdos_sharp (n : ℕ) (hn : 3 ≤ n) :
    ∃ P : Finset Pt, P.card = n ∧
      (∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ Collinear3 a b c) ∧
      (linesOf P).card = n := by
  classical
  let base : Finset Pt := (Finset.range (n - 1)).image fun k : ℕ => ((k : ℝ), (0 : ℝ))
  let apex : Pt := (0, 1)
  let P : Finset Pt := insert apex base
  have hapex_not : apex ∉ base := by
    intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    have h2 := congrArg Prod.snd hk
    norm_num at h2
  have hbase_card : base.card = n - 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (n - 1)
    · intro i j hij
      have h1 := congrArg Prod.fst hij
      exact Nat.cast_injective h1
  have hPcard : P.card = n := by
    rw [Finset.card_insert_of_notMem hapex_not, hbase_card]; omega
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ base :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have h1_mem : ((1 : ℝ), (0 : ℝ)) ∈ base :=
    Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
  have hnc : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ Collinear3 a b c :=
    ⟨((0 : ℝ), 0), Finset.mem_insert_of_mem h0_mem,
     ((1 : ℝ), 0), Finset.mem_insert_of_mem h1_mem,
     apex, Finset.mem_insert_self _ _, by unfold Collinear3 cross2; norm_num⟩
  have hge : n ≤ (linesOf P).card := hPcard ▸ de_bruijn_erdos_theorem P hnc
  -- Upper bound: every line in `linesOf P` is either `base` OR `{apex, x}` for some `x ∈ base`!
  have hsub : linesOf P ⊆ insert base (base.image fun x => ({apex, x} : Finset Pt)) := by
    intro L hL
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hL
    have huP := (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
    have hvP := (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2
    have huv_ne : u ≠ v := (Finset.mem_filter.mp huv).2
    rcases Finset.mem_insert.mp huP with rfl | huB <;>
    rcases Finset.mem_insert.mp hvP with rfl | hvB
    · exact (huv_ne rfl).elim
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hvB, ?_⟩)
      obtain ⟨kv, _, rfl⟩ := Finset.mem_image.mp hvB
      ext z
      simp only [lineOn, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, P]
      constructor
      · rintro (rfl | hzB)
        · exact ⟨Or.inl rfl, by unfold Collinear3 cross2; ring⟩
        · subst hzB; exact ⟨Or.inr hvB, by unfold Collinear3 cross2; ring⟩
      · rintro ⟨rfl | hzB, hcol⟩
        · exact Or.inl rfl
        · right
          obtain ⟨kz, _, rfl⟩ := Finset.mem_image.mp hzB
          unfold Collinear3 cross2 at hcol
          dsimp only [apex] at hcol
          have hk : (kz : ℝ) = (kv : ℝ) := by linarith
          exact Prod.ext hk rfl
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huB, ?_⟩)
      obtain ⟨ku, _, rfl⟩ := Finset.mem_image.mp huB
      ext z
      simp only [lineOn, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, P]
      constructor
      · rintro (rfl | hzB)
        · exact ⟨Or.inl rfl, by unfold Collinear3 cross2; ring⟩
        · subst hzB; exact ⟨Or.inr huB, by unfold Collinear3 cross2; ring⟩
      · rintro ⟨rfl | hzB, hcol⟩
        · exact Or.inl rfl
        · right
          obtain ⟨kz, _, rfl⟩ := Finset.mem_image.mp hzB
          unfold Collinear3 cross2 at hcol
          dsimp only [apex] at hcol
          have hk : (kz : ℝ) = (ku : ℝ) := by linarith
          exact Prod.ext hk rfl
    · have hLeq : lineOn P u v = base := by
        obtain ⟨ku, _, rfl⟩ := Finset.mem_image.mp huB
        obtain ⟨kv, _, rfl⟩ := Finset.mem_image.mp hvB
        have hkuv : (ku : ℝ) ≠ (kv : ℝ) := fun heq => huv_ne (Prod.ext heq rfl)
        ext z
        simp only [lineOn, Finset.mem_filter, Finset.mem_insert, P]
        constructor
        · rintro ⟨rfl | hzB, hcol⟩
          · unfold Collinear3 cross2 at hcol
            dsimp only [apex] at hcol
            exfalso; apply hkuv; linarith
          · exact hzB
        · intro hzB
          refine ⟨Or.inr hzB, ?_⟩
          obtain ⟨kz, _, rfl⟩ := Finset.mem_image.mp hzB
          unfold Collinear3 cross2; ring
      rw [hLeq]
      exact Finset.mem_insert_self base _
  have hle : (linesOf P).card ≤ n := by
    calc (linesOf P).card
        ≤ (insert base (base.image fun x => ({apex, x} : Finset Pt))).card := Finset.card_le_card hsub
      _ ≤ (base.image fun x => ({apex, x} : Finset Pt)).card + 1 := Finset.card_insert_le _ _
      _ ≤ base.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = n := by rw [hbase_card]; omega
  exact ⟨P, hPcard, hnc, le_antisymm hle hge⟩

end SylvesterGallai
