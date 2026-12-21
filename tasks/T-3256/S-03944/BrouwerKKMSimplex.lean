import Mathlib

/-!
# Kuhn Triangulation, KKM Theorem (1929), & Brouwer Fixed-Point Theorem on Δ^n (1911)
-/

open Filter Topology

namespace BrouwerKKMSimplex

/-! ## Section 1: Standard Simplex `Δ^n` & Cumulative-Sum Kuhn Triangulation -/

/-- Standard `n`-dimensional probability simplex `Δ^n ⊆ ℝ^{n+... -/
def Simplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin (n + 1), x i = 1}

private lemma continuous_finset_sum' {ι X : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isCompact_simplex (n : ℕ) : IsCompact (Simplex n) := by
  have hsub : Simplex n ⊆ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    have hle : x i ≤ ∑ j : Fin (n + 1), x j :=
      Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    linarith [hx.2]
  have hclosed : IsClosed (Simplex n) := by
    have h1 : IsClosed {x : Fin (n + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      have heq : {x : Fin (n + 1) → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin (n + 1), {x | 0 ≤ x i} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), x i = 1} :=
      isClosed_eq (continuous_finset_sum' Finset.univ _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Cumulative-sum padding `pad n M w : Fin (n + 2) → ℕ` send... -/
def pad (n M : ℕ) (w : Fin n → ℕ) (k : Fin (n + 2)) : ℕ :=
  if h0 : k.1 = 0 then 0
  else if h1 : k.1 ≤ n then w ⟨k.1 - 1, by omega⟩
  else M

/-- Integer barycentric coordinates `bary n M w i = pad (i + ... -/
def bary (n M : ℕ) (w : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  pad n M w i.succ - pad n M w i.castSucc

/-- Real point in `Δ^n` corresponding to grid vertex `w`. -/
noncomputable def baryPoint (n M : ℕ) (w : Fin n → ℕ) (i : Fin (n + 1)) : ℝ :=
  (bary n M w i : ℝ) / (M : ℝ)

/-- Natural-number version of `pad` for clean telescoping sums. -/
private def padNat (n M : ℕ) (w : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h0 : k = 0 then 0
  else if h : k ≤ n then w ⟨k - 1, by omega⟩
  else M

lemma pad_mono {n M : ℕ} {w : Fin n → ℕ} (hm : Monotone w) (hM : ∀ j, w j ≤ M) :
    Monotone (pad n M w) := by
  intro a b hab
  have hab' : a.1 ≤ b.1 := hab
  unfold pad
  by_cases ha0 : a.1 = 0
  · rw [dite_eq_left ha0]; exact Nat.zero_le _
  · rw [dite_eq_right ha0]
    have hb0 : b.1 ≠ 0 := by omega
    rw [dite_eq_right hb0]
    by_cases ha1 : a.1 ≤ n
    · rw [dite_eq_left ha1]
      by_cases hb1 : b.1 ≤ n
      · rw [dite_eq_left hb1]
        exact hm (show (⟨a.1 - 1, by omega⟩ : Fin n) ≤ ⟨b.1 - 1, by omega⟩ from by
          change a.1 - 1 ≤ b.1 - 1; omega)
      · rw [dite_eq_right hb1]; exact hM _
    · have hb1 : ¬ b.1 ≤ n := by omega
      rw [dite_eq_right ha1, dite_eq_right hb1]

lemma sum_bary_eq {n M : ℕ} {w : Fin n → ℕ} (hm : Monotone w) (hM : ∀ j, w j ≤ M) :
    ∑ i : Fin (n + 1), bary n M w i = M := by
  have hpm := pad_mono hm hM
  have hpad_eq : ∀ k : Fin (n + 2), pad n M w k = padNat n M w k.1 := fun _ => rfl
  have htel : ∀ k : ℕ, k ≤ n + 1 →
      ∑ i ∈ Finset.range k, (padNat n M w (i + 1) - padNat n M w i) = padNat n M w k := by
    intro k
    induction k with
    | zero => intro _; simp [padNat]
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega)]
      have hle : padNat n M w r ≤ padNat n M w (r + 1) := by
        rw [← hpad_eq ⟨r, by omega⟩, ← hpad_eq ⟨r + 1, by omega⟩]
        exact hpm (show (⟨r, by omega⟩ : Fin (n + 2)) ≤ ⟨r + 1, by omega⟩ from by
          change r ≤ r + 1; omega)
      omega
  have hrew : ∑ i : Fin (n + 1), bary n M w i =
      ∑ i ∈ Finset.range (n + 1), (padNat n M w (i + 1) - padNat n M w i) := by
    have h1 : ∑ i : Fin (n + 1), bary n M w i =
        ∑ i : Fin (n + 1), (padNat n M w (i.1 + 1) - padNat n M w i.1) :=
      Finset.sum_congr rfl fun i _ => rfl
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => padNat n M w (i + 1) - padNat n M w i)]
  rw [hrew, htel (n + 1) le_rfl]
  simp [padNat]

lemma baryPoint_mem_simplex {n M : ℕ} (hMpos : 1 ≤ M) {w : Fin n → ℕ}
    (hm : Monotone w) (hM : ∀ j, w j ≤ M) : baryPoint n M w ∈ Simplex n := by
  refine ⟨fun i => by unfold baryPoint; positivity, ?_⟩
  unfold baryPoint
  rw [← Finset.sum_div]
  have hsum : (∑ i : Fin (n + 1), (bary n M w i : ℝ)) = (M : ℝ) := by
    exact_mod_cast sum_bary_eq hm hM
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- A Kuhn `n`-simplex at grid resolution `M` in cumulative-s... -/
@[ext]
structure KuhnSimplex (n M : ℕ) where
  u : Fin n → Fin M
  σ : Equiv.Perm (Fin n)
  hu_mono : ∀ i j : Fin n, i ≤ j → (u i).1 ≤ (u j).1
  hcompat : ∀ i j : Fin n, i < j → (u i).1 = (u j).1 → (σ.symm j).1 < (σ.symm i).1

instance (n M : ℕ) : DecidableEq (KuhnSimplex n M) := fun s t =>
  if h : s.u = t.u ∧ s.σ = t.σ then isTrue (KuhnSimplex.ext h.1 h.2)
  else isFalse (fun heq => h ⟨congrArg KuhnSimplex.u heq, congrArg KuhnSimplex.σ heq⟩)

noncomputable instance (n M : ℕ) : Fintype (KuhnSimplex n M) := by
  classical
  let e : KuhnSimplex n M ≃
      {p : (Fin n → Fin M) × Equiv.Perm (Fin n) //
        (∀ i j : Fin n, i ≤ j → (p.1 i).1 ≤ (p.1 j).1) ∧
        ∀ i j : Fin n, i < j → (p.1 i).1 = (p.1 j).1 → (p.2.symm j).1 < (p.2.symm i).1} :=
    { toFun := fun s => ⟨(s.u, s.σ), ⟨s.hu_mono, s.hcompat⟩⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      left_inv := fun s => by cases s; rfl
      right_inv := fun p => by rcases p with ⟨⟨u, σ⟩, h⟩; rfl }
  exact Fintype.ofEquiv _ e.symm

/-- The `r`-th vertex (`r : Fin (n + 1)`) of a Kuhn `n`-simpl... -/
def KuhnSimplex.vertex {n M : ℕ} (s : KuhnSimplex n M) (r : Fin (n + 1)) (j : Fin n) : ℕ :=
  (s.u j).1 + if (s.σ.symm j).1 < r.1 then 1 else 0

lemma KuhnSimplex.vertex_mono {n M : ℕ} (s : KuhnSimplex n M) (r : Fin (n + 1)) :
    Monotone (s.vertex r) := by
  intro i j hij
  rcases eq_or_lt_of_le (s.hu_mono i j hij) with heq | hlt
  · rcases eq_or_lt_of_le hij with rfl | hlt_ij
    · exact le_rfl
    · have hc := s.hcompat i j hlt_ij heq
      unfold KuhnSimplex.vertex
      split_ifs <;> omega
  · unfold KuhnSimplex.vertex
    split_ifs <;> omega

lemma KuhnSimplex.vertex_le {n M : ℕ} (s : KuhnSimplex n M) (r : Fin (n + 1)) (j : Fin n) :
    s.vertex r j ≤ M := by
  unfold KuhnSimplex.vertex
  have hj := (s.u j).2
  split_ifs <;> omega

lemma KuhnSimplex.baryPoint_dist_le {n M : ℕ} (hM : 1 ≤ M) (s : KuhnSimplex n M)
    (r₁ r₂ : Fin (n + 1)) (i : Fin (n + 1)) :
    |baryPoint n M (s.vertex r₁) i - baryPoint n M (s.vertex r₂) i| ≤ 1 / (M : ℝ) := by
  have hpad_diff : ∀ k : Fin (n + 2),
      pad n M (s.vertex r₁) k ≤ pad n M (s.vertex r₂) k + 1 ∧
      pad n M (s.vertex r₂) k ≤ pad n M (s.vertex r₁) k + 1 := fun k => by
    unfold pad KuhnSimplex.vertex
    split_ifs <;> omega
  have hmono_r : ∀ a b : Fin (n + 1), a.1 ≤ b.1 →
      ∀ k : Fin (n + 2), pad n M (s.vertex a) k ≤ pad n M (s.vertex b) k ∧
        pad n M (s.vertex b) k ≤ pad n M (s.vertex a) k + 1 := fun a b hab k => by
    unfold pad KuhnSimplex.vertex
    split_ifs <;> omega
  have hbary_diff : ∀ a b : Fin (n + 1), a.1 ≤ b.1 →
      (bary n M (s.vertex a) i : ℤ) - (bary n M (s.vertex b) i : ℤ) ∈ Set.Icc (-1 : ℤ) 1 := fun a b hab => by
    have h1 := hmono_r a b hab i.succ
    have h2 := hmono_r a b hab i.castSucc
    have hm1 : pad n M (s.vertex a) i.castSucc ≤ pad n M (s.vertex a) i.succ :=
      pad_mono (s.vertex_mono a) (s.vertex_le a) (Fin.castSucc_le_succ i)
    have hm2 : pad n M (s.vertex b) i.castSucc ≤ pad n M (s.vertex b) i.succ :=
      pad_mono (s.vertex_mono b) (s.vertex_le b) (Fin.castSucc_le_succ i)
    unfold bary
    simp only [Set.mem_Icc]
    omega
  have hint : |(bary n M (s.vertex r₁) i : ℝ) - (bary n M (s.vertex r₂) i : ℝ)| ≤ 1 := by
    rcases le_total r₁.1 r₂.1 with h12 | h21
    · have h := hbary_diff r₁ r₂ h12
      rw [abs_le]; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · have h := hbary_diff r₂ r₁ h21
      rw [abs_sub_comm, abs_le]; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  unfold baryPoint
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [← sub_div, abs_div, abs_of_pos hMpos]
  exact div_le_div_of_nonneg_right hint (le_of_lt hMpos)

/-! ## Section 2: Kuhn Facet Pivot Involution & Odd-Parity Sperner Lemma -/

/-- A Sperner coloring `c : (Fin n → ℕ) → Fin (n + 1)` assign... -/
def IsSpernerColoring (n M : ℕ) (c : (Fin n → ℕ) → Fin (n + 1)) : Prop :=
  ∀ w : Fin n → ℕ, Monotone w → (∀ j, w j ≤ M) → bary n M w (c w) ≠ 0

/-- A simplex is panchromatic iff its vertices exhibit all `n... -/
def IsPanchromatic {n M : ℕ} (c : (Fin n → ℕ) → Fin (n + 1)) (s : KuhnSimplex n M) : Prop :=
  Function.Surjective (fun r : Fin (n + 1) => c (s.vertex r))

/-- A facet `(s, r)` of a `(n + 1)`-simplex is a door iff its... -/
def IsDoor {n M : ℕ} (c : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (s : KuhnSimplex (n + 1) M) (r : Fin (n + 2)) : Prop :=
  ∀ k : Fin (n + 1), ∃ t : Fin (n + 2), t ≠ r ∧ c (s.vertex t) = k.castSucc

/-- Left cyclic shift permutation on `Fin (n + 1)`: `k ↦ (k +... -/
def finCycleLeft (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun k := if h : k.1 + 1 < n + 1 then ⟨k.1 + 1, h⟩ else ⟨0, Nat.zero_lt_succ n⟩
  invFun k := if h : k.1 = 0 then ⟨n, Nat.lt_succ_self n⟩ else ⟨k.1 - 1, by omega⟩
  left_inv k := by
    dsimp only
    by_cases h1 : k.1 + 1 < n + 1
    · rw [dite_eq_left h1]
      have h2 : ¬ (k.1 + 1 = 0) := by omega
      rw [dite_eq_right h2]
      exact Fin.ext (by simp)
    · rw [dite_eq_right h1, dite_eq_left rfl]
      exact Fin.ext (by have := k.2; simp only [Fin.val_mk]; omega)
  right_inv k := by
    dsimp only
    by_cases h1 : k.1 = 0
    · rw [dite_eq_left h1]
      have h2 : ¬ (n + 1 < n + 1) := by omega
      rw [dite_eq_right h2]
      exact Fin.ext h1.symm
    · rw [dite_eq_right h1]
      have h2 : k.1 - 1 + 1 < n + 1 := by have := k.2; omega
      rw [dite_eq_left h2]
      exact Fin.ext (by simp; omega)

/-- Boundary facet predicate for `(s, r)` in `KuhnSimplex (n ... -/
def IsBdryFacet {n M : ℕ} (s : KuhnSimplex (n + 1) M) (r : Fin (n + 2)) : Prop :=
  (r.1 = 0 ∧ (s.u (s.σ 0)).1 + 1 = M) ∨
  (r.1 = n + 1 ∧ (s.u (s.σ (Fin.last n))).1 = 0) ∨
  (∃ (hr0 : 0 < r.1) (hrn : r.1 < n + 1),
    let a := s.σ ⟨r.1 - 1, by omega⟩
    let b := s.σ ⟨r.1, hrn⟩
    b.1 + 1 = a.1 ∧ (s.u b).1 = (s.u a).1)

/-- The unique `x_{n+1} = 0` boundary face condition: `r = 0`... -/
def IsTopFace {n M : ℕ} (s : KuhnSimplex (n + 1) M) (r : Fin (n + 2)) : Prop :=
  r.1 = 0 ∧ (s.u (s.σ 0)).1 + 1 = M

/-- On the `x_{n+1} = 0` boundary face, `σ 0 = Fin.last n` an... -/
lemma topFace_sigma_zero {n M : ℕ} {s : KuhnSimplex (n + 1) M} {r : Fin (n + 2)}
    (htop : IsTopFace s r) : s.σ 0 = Fin.last n ∧ (s.u (Fin.last n)).1 + 1 = M := by
  have h1 : s.σ 0 = Fin.last n := by
    by_contra hne
    have hlt : s.σ 0 < Fin.last n := lt_of_le_of_ne (Fin.le_last _) hne
    have hle := s.hu_mono _ _ (le_of_lt hlt)
    have hlast_lt := (s.u (Fin.last n)).2
    have htop2 := htop.2
    have heq : (s.u (s.σ 0)).1 = (s.u (Fin.last n)).1 := by omega
    have hc := s.hcompat (s.σ 0) (Fin.last n) hlt heq
    rw [Equiv.symm_apply_apply] at hc
    exact Nat.not_lt_zero _ hc
  exact ⟨h1, h1 ▸ htop.2⟩

/-- On any NON-top boundary facet (`IsBdryFacet ∧ ¬ IsTopFace... -/
lemma not_isDoor_of_nonTop_bdry {n M : ℕ} {c : (Fin (n + 1) → ℕ) → Fin (n + 2)}
    (hc : IsSpernerColoring (n + 1) M c) {s : KuhnSimplex (n + 1) M} {r : Fin (n + 2)}
    (hbd : IsBdryFacet s r) (hnt : ¬ IsTopFace s r) : ¬ IsDoor c s r := by
  rcases hbd with htop | ⟨hr_last, hu0⟩ | ⟨hr0, hrn, hba, huba⟩
  · exact (hnt htop).elim
  ·
    have hσlast : s.σ (Fin.last n) = 0 := by
      by_contra hne
      have hpos : (0 : Fin (n + 1)) < s.σ (Fin.last n) := Fin.pos_iff_ne_zero.mpr hne
      have hle := s.hu_mono _ _ (le_of_lt hpos)
      have heq : (s.u 0).1 = (s.u (s.σ (Fin.last n))).1 := by omega
      have hcomp := s.hcompat 0 (s.σ (Fin.last n)) hpos heq
      rw [Equiv.symm_apply_apply] at hcomp
      have hlt_n := (s.σ.symm 0).2
      simp only [Fin.val_last] at hcomp; omega
    have hu0' : (s.u 0).1 = 0 := hσlast ▸ hu0
    intro hdoor
    obtain ⟨t, htr, hct⟩ := hdoor 0
    have ht_lt : t.1 < n + 1 := by
      have : t.1 ≠ r.1 := fun h => htr (Fin.ext h)
      omega
    have hv0 : s.vertex t 0 = 0 := by
      unfold KuhnSimplex.vertex
      have hsymm : (s.σ.symm 0).1 = n := by rw [← hσlast, Equiv.symm_apply_apply]; rfl
      rw [hu0', hsymm, if_neg (by omega)]
    have hb0 : bary (n + 1) M (s.vertex t) (0 : Fin (n + 2)) = 0 := by
      simp [bary, pad, hv0]
    have hsp := hc (s.vertex t) (s.vertex_mono t) (s.vertex_le t)
    rw [hct] at hsp
    exact hsp hb0
  ·
    set a := s.σ ⟨r.1 - 1, by omega⟩
    set b := s.σ ⟨r.1, hrn⟩
    intro hdoor
    obtain ⟨t, htr, hct⟩ := hdoor a
    have htr' : t.1 ≠ r.1 := fun h => htr (Fin.ext h)
    have hveq : s.vertex t a = s.vertex t b := by
      unfold KuhnSimplex.vertex
      have hsa : (s.σ.symm a).1 = r.1 - 1 := by simp [a]
      have hsb : (s.σ.symm b).1 = r.1 := by simp [b]
      rw [hsa, hsb, huba]
      split_ifs <;> omega
    have hba0 : bary (n + 1) M (s.vertex t) a.castSucc = 0 := by
      unfold bary pad
      have ha1 : a.1 ≠ 0 := by omega
      have ha2 : a.1 ≤ n + 1 := by omega
      have hasucc1 : a.1 + 1 ≤ n + 1 := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, hasucc1, ha1, ha2, Nat.add_sub_cancel]
      have ha_lt := a.2
      have hb_eq : (⟨a.1 - 1, by omega⟩ : Fin (n + 1)) = b := Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [hb_eq, hveq, Nat.sub_self]
    have hsp := hc (s.vertex t) (s.vertex_mono t) (s.vertex_le t)
    rw [hct] at hsp
    exact hsp hba0

/-- Explicit Kuhn facet pivot on any interior facet `(s, r)` ... -/
def kuhnPivot {n M : ℕ} (s : KuhnSimplex (n + 1) M) (r : Fin (n + 2))
    (hint : ¬ IsBdryFacet s r) : KuhnSimplex (n + 1) M × Fin (n + 2) :=
  if hr0 : r.1 = 0 then
    have hltM : (s.u (s.σ 0)).1 + 1 < M := by
      have h1 := (s.u (s.σ 0)).2
      have h2 : (s.u (s.σ 0)).1 + 1 ≠ M := fun heq => hint (Or.inl ⟨hr0, heq⟩)
      omega
    let u' : Fin (n + 1) → Fin M := Function.update s.u (s.σ 0) ⟨(s.u (s.σ 0)).1 + 1, hltM⟩
    let σ' : Equiv.Perm (Fin (n + 1)) := s.σ.trans (finCycleLeft n) |> fun _ => (finCycleLeft n).trans s.σ
    have hu'_mono : ∀ i j : Fin (n + 1), i ≤ j → (u' i).1 ≤ (u' j).1 := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt_ij
      · exact le_rfl
      · dsimp only [u']
        by_cases hi : i = s.σ 0
        · subst hi
          have hj_ne : j ≠ s.σ 0 := ne_of_gt hlt_ij
          rw [Function.update_self, Function.update_of_ne hj_ne]
          have hle := s.hu_mono _ _ (le_of_lt hlt_ij)
          have hne_u : (s.u (s.σ 0)).1 ≠ (s.u j).1 := fun heq => by
            have hc := s.hcompat (s.σ 0) j hlt_ij heq
            rw [Equiv.symm_apply_apply] at hc; exact Nat.not_lt_zero _ hc
          dsimp only; omega
        · rw [Function.update_of_ne hi]
          by_cases hj : j = s.σ 0
          · subst hj; rw [Function.update_self]; have := s.hu_mono _ _ (le_of_lt hlt_ij); dsimp only; omega
          · rw [Function.update_of_ne hj]; exact s.hu_mono _ _ (le_of_lt hlt_ij)
    have hcompat' : ∀ i j : Fin (n + 1), i < j → (u' i).1 = (u' j).1 → (σ'.symm j).1 < (σ'.symm i).1 := by
      intro i j hij heq
      have hsymm_val : ∀ x : Fin (n + 1), (σ'.symm x).1 =
          if (s.σ.symm x).1 = 0 then n else (s.σ.symm x).1 - 1 := fun x => by
        dsimp only [σ', finCycleLeft, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
        split_ifs <;> rfl
      have hsymm_ne0 : ∀ x : Fin (n + 1), x ≠ s.σ 0 → (s.σ.symm x).1 ≠ 0 := fun x hx h => hx (by
        have := congrArg s.σ (Fin.ext h : s.σ.symm x = 0); simpa using this)
      rw [hsymm_val j, hsymm_val i]
      dsimp only [u'] at heq
      by_cases hi : i = s.σ 0
      · subst hi
        have hs0 : (s.σ.symm (s.σ 0)).1 = 0 := by simp
        rw [if_pos hs0, if_neg (hsymm_ne0 j (ne_of_gt hij))]
        have := (s.σ.symm j).2; omega
      · by_cases hj : j = s.σ 0
        · subst hj
          rw [Function.update_of_ne hi, Function.update_self] at heq
          have hle := s.hu_mono _ _ (le_of_lt hij)
          dsimp only at heq; omega
        · rw [Function.update_of_ne hi, Function.update_of_ne hj] at heq
          have hc := s.hcompat i j hij heq
          have hsi := hsymm_ne0 i hi; have hsj := hsymm_ne0 j hj
          rw [if_neg hsj, if_neg hsi]; omega
    (⟨u', σ', hu'_mono, hcompat'⟩, Fin.last (n + 1))
  else if hrn : r.1 = n + 1 then
    have hgt0 : 0 < (s.u (s.σ (Fin.last n))).1 := by
      have hne : (s.u (s.σ (Fin.last n))).1 ≠ 0 := fun h => hint (Or.inr (Or.inl ⟨hrn, h⟩))
      omega
    let u' : Fin (n + 1) → Fin M :=
      Function.update s.u (s.σ (Fin.last n)) ⟨(s.u (s.σ (Fin.last n))).1 - 1, by
        have := (s.u (s.σ (Fin.last n))).2; omega⟩
    let σ' : Equiv.Perm (Fin (n + 1)) := (finCycleLeft n).symm.trans s.σ
    have hu'_mono : ∀ i j : Fin (n + 1), i ≤ j → (u' i).1 ≤ (u' j).1 := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt_ij
      · exact le_rfl
      · dsimp only [u']
        by_cases hj : j = s.σ (Fin.last n)
        · subst hj
          have hi_ne : i ≠ s.σ (Fin.last n) := ne_of_lt hlt_ij
          rw [Function.update_of_ne hi_ne, Function.update_self]
          have hle := s.hu_mono _ _ (le_of_lt hlt_ij)
          have hne_u : (s.u i).1 ≠ (s.u (s.σ (Fin.last n))).1 := fun heq => by
            have hc := s.hcompat i (s.σ (Fin.last n)) hlt_ij heq
            rw [Equiv.symm_apply_apply] at hc
            have := (s.σ.symm i).2; simp only [Fin.val_last] at hc; omega
          dsimp only; omega
        · rw [Function.update_of_ne hj]
          by_cases hi : i = s.σ (Fin.last n)
          · subst hi; rw [Function.update_self]; have := s.hu_mono _ _ (le_of_lt hlt_ij); dsimp only; omega
          · rw [Function.update_of_ne hi]; exact s.hu_mono _ _ (le_of_lt hlt_ij)
    have hcompat' : ∀ i j : Fin (n + 1), i < j → (u' i).1 = (u' j).1 → (σ'.symm j).1 < (σ'.symm i).1 := by
      intro i j hij heq
      have hsymm_val : ∀ x : Fin (n + 1), (σ'.symm x).1 =
          if (s.σ.symm x).1 + 1 < n + 1 then (s.σ.symm x).1 + 1 else 0 := fun x => by
        dsimp only [σ', finCycleLeft, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.coe_fn_mk]
        split_ifs <;> rfl
      have hsymm_ltn : ∀ x : Fin (n + 1), x ≠ s.σ (Fin.last n) → (s.σ.symm x).1 < n := fun x hx => by
        have hlt := (s.σ.symm x).2
        have hne : (s.σ.symm x).1 ≠ n := fun h => hx (by
          have := congrArg s.σ (Fin.ext h : s.σ.symm x = Fin.last n); simpa using this)
        omega
      rw [hsymm_val j, hsymm_val i]
      dsimp only [u'] at heq
      by_cases hj : j = s.σ (Fin.last n)
      · subst hj
        have hsl : (s.σ.symm (s.σ (Fin.last n))).1 = n := by simp
        have hsi := hsymm_ltn i (ne_of_lt hij)
        rw [if_neg (by omega), if_pos (by omega)]; omega
      · by_cases hi : i = s.σ (Fin.last n)
        · subst hi
          rw [Function.update_self, Function.update_of_ne hj] at heq
          have hle := s.hu_mono _ _ (le_of_lt hij)
          dsimp only at heq; omega
        · rw [Function.update_of_ne hi, Function.update_of_ne hj] at heq
          have hc := s.hcompat i j hij heq
          have hsi := hsymm_ltn i hi; have hsj : (s.σ.symm j).1 < n := by omega
          rw [if_pos (by omega), if_pos (by omega)]; omega
    (⟨u', σ', hu'_mono, hcompat'⟩, 0)
  else
    have hr0' : 0 < r.1 := by omega
    have hrn' : r.1 < n + 1 := by omega
    let r₁ : Fin (n + 1) := ⟨r.1 - 1, by omega⟩
    let r₂ : Fin (n + 1) := ⟨r.1, hrn'⟩
    let σ' : Equiv.Perm (Fin (n + 1)) := (Equiv.swap r₁ r₂).trans s.σ
    have hcompat' : ∀ i j : Fin (n + 1), i < j → (s.u i).1 = (s.u j).1 → (σ'.symm j).1 < (σ'.symm i).1 := by
      intro i j hij heq
      have hc := s.hcompat i j hij heq
      by_cases hcase : s.σ.symm j = r₁ ∧ s.σ.symm i = r₂
      · exfalso
        have hj_eq : j = s.σ r₁ := by rw [← hcase.1, Equiv.apply_symm_apply]
        have hi_eq : i = s.σ r₂ := by rw [← hcase.2, Equiv.apply_symm_apply]
        have hstep : i.1 + 1 = j.1 := by
          by_contra hne
          have hmid_lt : i.1 + 1 < j.1 := by
            have : i.1 < j.1 := hij; omega
          let k : Fin (n + 1) := ⟨i.1 + 1, by have := j.2; omega⟩
          have hik : i < k := by change i.1 < i.1 + 1; omega
          have hkj : k < j := hmid_lt
          have huk : (s.u k).1 = (s.u i).1 := by
            have h1 := s.hu_mono _ _ (le_of_lt hik)
            have h2 := s.hu_mono _ _ (le_of_lt hkj)
            omega
          have hc1 := s.hcompat i k hik huk.symm
          have hc2 := s.hcompat k j hkj (huk.trans heq)
          rw [hcase.2] at hc1
          rw [hcase.1] at hc2
          dsimp only [r₁, r₂] at hc1 hc2; omega
        exact hint (Or.inr (Or.inr ⟨hr0', hrn', by rw [← hi_eq, ← hj_eq]; exact hstep,
          by rw [← hi_eq, ← hj_eq]; exact heq⟩))
      · have hval : ∀ x : Fin (n + 1), σ'.symm x = Equiv.swap r₁ r₂ (s.σ.symm x) := fun x => rfl
        rw [hval j, hval i]
        by_cases hj1 : s.σ.symm j = r₁
        · have hi2 : s.σ.symm i ≠ r₂ := fun h => hcase ⟨hj1, h⟩
          have hi1 : s.σ.symm i ≠ r₁ := fun h => by rw [hj1, h] at hc; exact lt_irrefl _ hc
          rw [hj1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          have hne_v : (s.σ.symm i).1 ≠ r₂.1 := fun h => hi2 (Fin.ext h)
          rw [hj1] at hc; dsimp only [r₁, r₂] at hc hne_v ⊢; omega
        · by_cases hj2 : s.σ.symm j = r₂
          · have hi1 : s.σ.symm i ≠ r₁ := fun h => by rw [hj2, h] at hc; dsimp only [r₁, r₂] at hc; omega
            have hi2 : s.σ.symm i ≠ r₂ := fun h => by rw [hj2, h] at hc; exact lt_irrefl _ hc
            rw [hj2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
            rw [hj2] at hc; dsimp only [r₁, r₂] at hc ⊢; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
            by_cases hi1 : s.σ.symm i = r₁
            · rw [hi1, Equiv.swap_apply_left]; rw [hi1] at hc; dsimp only [r₁, r₂] at hc ⊢; omega
            · by_cases hi2 : s.σ.symm i = r₂
              · rw [hi2, Equiv.swap_apply_right]
                have hne_v : (s.σ.symm j).1 ≠ r₁.1 := fun h => hj1 (Fin.ext h)
                rw [hi2] at hc; dsimp only [r₁, r₂] at hc hne_v ⊢; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]; exact hc
    (⟨s.u, σ', s.hu_mono, hcompat'⟩, r)

lemma kuhnPivot_ne {n M : ℕ} (s : KuhnSimplex (n + 1) M) (r : Fin (n + 2))
    (hint : ¬ IsBdryFacet s r) : kuhnPivot s r hint ≠ (s, r) := by
  unfold kuhnPivot
  split_ifs with hr0 hrn
  · intro heq
    have hr := congrArg (fun p => p.2.1) heq
    simp [hr0] at hr
  · intro heq
    have hr := congrArg (fun p => p.2.1) heq
    simp [hrn] at hr
  · intro heq
    have hσ := congrArg (fun p => p.1.σ ⟨r.1, by omega⟩) heq
    dsimp only [Equiv.trans_apply] at hσ
    rw [Equiv.swap_apply_right] at hσ
    have h1 := s.σ.injective hσ
    have h2 := congrArg Fin.val h1
    dsimp only at h2; omega

lemma kuhnPivot_not_bdry {n M : ℕ} (s : KuhnSimplex (n + 1) M) (r : Fin (n + 2))
    (hint : ¬ IsBdryFacet s r) : ¬ IsBdryFacet (kuhnPivot s r hint).1 (kuhnPivot s r hint).2 := by
  unfold kuhnPivot
  split_ifs with hr0 hrn
  ·
    rintro (⟨h0, _⟩ | ⟨_, hu0⟩ | ⟨_, hrn', _⟩)
    · simp at h0
    · dsimp only at hu0
      have hσlast : ((finCycleLeft n).trans s.σ) (Fin.last n) = s.σ 0 := by
        simp [finCycleLeft]
      rw [hσlast, Function.update_self] at hu0
      dsimp only at hu0; omega
    · simp at hrn'
  ·
    rintro (⟨_, huM⟩ | ⟨hlast, _⟩ | ⟨hpos, _⟩)
    · dsimp only at huM
      have hσ0 : ((finCycleLeft n).symm.trans s.σ) 0 = s.σ (Fin.last n) :=
        congrArg s.σ (Fin.ext (by simp [finCycleLeft, Fin.last]))
      rw [hσ0, Function.update_self] at huM
      dsimp only at huM
      have hgt0 : 0 < (s.u (s.σ (Fin.last n))).1 := by
        have hne : (s.u (s.σ (Fin.last n))).1 ≠ 0 := fun h => hint (Or.inr (Or.inl ⟨hrn, h⟩))
        omega
      have := (s.u (s.σ (Fin.last n))).2; omega
    · simp at hlast
    · simp at hpos
  ·
    rintro (⟨h0, _⟩ | ⟨hl, _⟩ | ⟨_, _, hstep, hueq⟩)
    · exact hr0 h0
    · exact hrn hl
    · dsimp only [Equiv.trans_apply] at hstep hueq
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hstep hueq
      set a := s.σ ⟨r.1 - 1, by omega⟩
      set b := s.σ ⟨r.1, by omega⟩
      have hab : a < b := by change a.1 < b.1; omega
      have hc := s.hcompat a b hab hueq
      simp only [a, b, Equiv.symm_apply_apply] at hc
      omega

lemma kuhnPivot_involutive {n M : ℕ} (s : KuhnSimplex (n + 1) M) (r : Fin (n + 2))
    (hint : ¬ IsBdryFacet s r) :
    kuhnPivot (kuhnPivot s r hint).1 (kuhnPivot s r hint).2 (kuhnPivot_not_bdry s r hint) = (s, r) := by
  let p := kuhnPivot s r hint
  by_cases hr0 : r.1 = 0
  · have hp_r : p.2 = Fin.last (n + 1) := by dsimp only [p]; unfold kuhnPivot; rw [dite_eq_left hr0]
    have hp_σ : p.1.σ = (finCycleLeft n).trans s.σ := by dsimp only [p]; unfold kuhnPivot; rw [dite_eq_left hr0]
    have hp_u : ∀ j : Fin (n + 1), (p.1.u j).1 = if j = s.σ 0 then (s.u (s.σ 0)).1 + 1 else (s.u j).1 := fun j => by
      dsimp only [p]; unfold kuhnPivot; rw [dite_eq_left hr0]; dsimp only
      by_cases hj : j = s.σ 0
      · subst hj; rw [Function.update_self, if_pos rfl]
      · rw [Function.update_of_ne hj, if_neg hj]
    have hp_r0 : ¬ p.2.1 = 0 := by rw [hp_r]; simp
    have hp_rn : p.2.1 = n + 1 := by rw [hp_r]; simp
    have hσl : p.1.σ (Fin.last n) = s.σ 0 := by
      rw [hp_σ]; exact congrArg s.σ (Fin.ext (by simp [finCycleLeft, Fin.last]))
    change kuhnPivot p.1 p.2 (kuhnPivot_not_bdry s r hint) = (s, r)
    unfold kuhnPivot
    rw [dite_eq_right hp_r0, dite_eq_left hp_rn]
    refine Prod.ext (KuhnSimplex.ext ?_ ?_) (Fin.ext hr0.symm)
    · funext j; apply Fin.ext; dsimp only
      by_cases hj : j = p.1.σ (Fin.last n)
      · subst hj; rw [Function.update_self]; dsimp only; rw [hσl, hp_u (s.σ 0), if_pos rfl]; omega
      · rw [Function.update_of_ne hj, hp_u j, if_neg (hσl ▸ hj)]
    · ext k; dsimp only [Equiv.trans_apply]; rw [hp_σ]; dsimp only [Equiv.trans_apply]; rw [Equiv.apply_symm_apply]
  · by_cases hrn : r.1 = n + 1
    · have hgt0 : 0 < (s.u (s.σ (Fin.last n))).1 := by
        have hne : (s.u (s.σ (Fin.last n))).1 ≠ 0 := fun h => hint (Or.inr (Or.inl ⟨hrn, h⟩))
        omega
      have hp_r : p.2 = 0 := by dsimp only [p]; unfold kuhnPivot; rw [dite_eq_right hr0, dite_eq_left hrn]
      have hp_σ : p.1.σ = (finCycleLeft n).symm.trans s.σ := by
        dsimp only [p]; unfold kuhnPivot; rw [dite_eq_right hr0, dite_eq_left hrn]
      have hp_u : ∀ j : Fin (n + 1), (p.1.u j).1 = if j = s.σ (Fin.last n) then (s.u (s.σ (Fin.last n))).1 - 1 else (s.u j).1 := fun j => by
        dsimp only [p]; unfold kuhnPivot; rw [dite_eq_right hr0, dite_eq_left hrn]; dsimp only
        by_cases hj : j = s.σ (Fin.last n)
        · subst hj; rw [Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne hj, if_neg hj]
      have hp_r0 : p.2.1 = 0 := by rw [hp_r]; rfl
      have hσ0 : p.1.σ 0 = s.σ (Fin.last n) := by
        rw [hp_σ]; exact congrArg s.σ (Fin.ext (by simp [finCycleLeft, Fin.last]))
      change kuhnPivot p.1 p.2 (kuhnPivot_not_bdry s r hint) = (s, r)
      unfold kuhnPivot
      rw [dite_eq_left hp_r0]
      refine Prod.ext (KuhnSimplex.ext ?_ ?_) (Fin.ext (by simp [hrn]))
      · funext j; apply Fin.ext; dsimp only
        by_cases hj : j = p.1.σ 0
        · subst hj; rw [Function.update_self]; dsimp only; rw [hσ0, hp_u (s.σ (Fin.last n)), if_pos rfl]; omega
        · rw [Function.update_of_ne hj, hp_u j, if_neg (hσ0 ▸ hj)]
      · ext k; dsimp only [Equiv.trans_apply]; rw [hp_σ]; dsimp only [Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
    · have hrn' : r.1 < n + 1 := by have := r.2; omega
      let r₁ : Fin (n + 1) := ⟨r.1 - 1, by omega⟩
      let r₂ : Fin (n + 1) := ⟨r.1, hrn'⟩
      have hp_r : p.2 = r := by dsimp only [p]; unfold kuhnPivot; rw [dite_eq_right hr0, dite_eq_right hrn]
      have hp_u : p.1.u = s.u := by dsimp only [p]; unfold kuhnPivot; rw [dite_eq_right hr0, dite_eq_right hrn]
      have hp_σ : p.1.σ = (Equiv.swap r₁ r₂).trans s.σ := by
        dsimp only [p]; unfold kuhnPivot; rw [dite_eq_right hr0, dite_eq_right hrn]
      have hp_r0 : ¬ p.2.1 = 0 := hp_r ▸ hr0
      have hp_rn : ¬ p.2.1 = n + 1 := hp_r ▸ hrn
      change kuhnPivot p.1 p.2 (kuhnPivot_not_bdry s r hint) = (s, r)
      unfold kuhnPivot
      rw [dite_eq_right hp_r0, dite_eq_right hp_rn]
      refine Prod.ext (KuhnSimplex.ext hp_u ?_) hp_r
      ext k; dsimp only [Equiv.trans_apply]; rw [hp_σ]; dsimp only [Equiv.trans_apply]
      have heq1 : (⟨p.2.1 - 1, by omega⟩ : Fin (n + 1)) = r₁ := Fin.ext (by simp [hp_r, r₁])
      have heq2 : (⟨p.2.1, by omega⟩ : Fin (n + 1)) = r₂ := Fin.ext (by simp [hp_r, r₂])
      rw [heq1, heq2, Equiv.swap_apply_self]

lemma kuhnPivot_isDoor {n M : ℕ} {c : (Fin (n + 1) → ℕ) → Fin (n + 2)}
    (s : KuhnSimplex (n + 1) M) (r : Fin (n + 2)) (hint : ¬ IsBdryFacet s r)
    (hdoor : IsDoor c s r) :
    IsDoor c (kuhnPivot s r hint).1 (kuhnPivot s r hint).2 := by
  intro k
  obtain ⟨t, htr, hct⟩ := hdoor k
  unfold kuhnPivot
  split_ifs with hr0 hrn
  · have ht_pos : 0 < t.1 := by
      have : t.1 ≠ 0 := fun h => htr (Fin.ext (h.trans hr0.symm))
      omega
    refine ⟨⟨t.1 - 1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega, ?_⟩
    rw [← hct]; congr 1
    funext j; unfold KuhnSimplex.vertex
    have hsymm_val : (((finCycleLeft n).trans s.σ).symm j).1 =
        if (s.σ.symm j).1 = 0 then n else (s.σ.symm j).1 - 1 := by
      dsimp only [Equiv.symm_trans_apply, finCycleLeft, Equiv.coe_fn_symm_mk]
      split_ifs <;> rfl
    dsimp only; rw [hsymm_val]
    by_cases hj : j = s.σ 0
    · subst hj; rw [Function.update_self]
      have hs0 : (s.σ.symm (s.σ 0)).1 = 0 := by simp
      rw [hs0]; simp only [↓reduceIte, ht_pos]
      rw [if_neg (by have := t.2; omega)]
    · rw [Function.update_of_ne hj]
      have hsj : (s.σ.symm j).1 ≠ 0 := fun h => hj (by
        have : s.σ.symm j = 0 := Fin.ext h
        have := congrArg s.σ this; simpa using this)
      rw [if_neg hsj]
      congr 1; exact if_congr (by omega) rfl rfl
  · have ht_lt : t.1 < n + 1 := by
      have : t.1 ≠ n + 1 := fun h => htr (Fin.ext (h.trans hrn.symm))
      omega
    refine ⟨⟨t.1 + 1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this, ?_⟩
    rw [← hct]; congr 1
    funext j; unfold KuhnSimplex.vertex
    have hsymm_val : (((finCycleLeft n).symm.trans s.σ).symm j).1 =
        if (s.σ.symm j).1 + 1 < n + 1 then (s.σ.symm j).1 + 1 else 0 := by
      dsimp only [Equiv.symm_trans_apply, Equiv.symm_symm, finCycleLeft, Equiv.coe_fn_mk]
      split_ifs <;> rfl
    dsimp only; rw [hsymm_val]
    by_cases hj : j = s.σ (Fin.last n)
    · subst hj; rw [Function.update_self]
      have hsl : (s.σ.symm (s.σ (Fin.last n))).1 = n := by simp
      have hgt0 : 0 < (s.u (s.σ (Fin.last n))).1 := by
        have hne : (s.u (s.σ (Fin.last n))).1 ≠ 0 := fun h => hint (Or.inr (Or.inl ⟨hrn, h⟩))
        omega
      dsimp only
      rw [hsl, if_neg (by omega : ¬ n + 1 < n + 1), if_pos (by omega : 0 < t.1 + 1),
        if_neg (by omega : ¬ n < t.1)]
      omega
    · rw [Function.update_of_ne hj]
      have hsj : (s.σ.symm j).1 < n := by
        have hlt := (s.σ.symm j).2
        have hne : (s.σ.symm j).1 ≠ n := fun h => hj (by
          have : s.σ.symm j = Fin.last n := Fin.ext h
          have := congrArg s.σ this; simpa using this)
        omega
      rw [if_pos (by omega : (s.σ.symm j).1 + 1 < n + 1)]
      congr 1; exact if_congr (by omega) rfl rfl
  · refine ⟨t, htr, ?_⟩
    rw [← hct]; congr 1
    funext j; unfold KuhnSimplex.vertex; dsimp only [Equiv.symm_trans_apply]
    have htr' : t.1 ≠ r.1 := fun h => htr (Fin.ext h)
    congr 1; apply if_congr ?_ rfl rfl
    rw [Equiv.symm_swap]
    by_cases hj1 : s.σ.symm j = ⟨r.1 - 1, by omega⟩
    · rw [hj1, Equiv.swap_apply_left]; dsimp only; omega
    · by_cases hj2 : s.σ.symm j = ⟨r.1, by omega⟩
      · rw [hj2, Equiv.swap_apply_right]; dsimp only; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]

/-- Parity helper: any finite set admitting a fixed-point-fre... -/
private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  suffices h : ∀ k : ℕ, ∀ T : Finset α, T.card = k →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → Even T.card from
    h S.card S rfl hmem hinv hne
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hcard hm hi hn
    by_cases hT : T = ∅
    · subst hT; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hfa : f a ∈ T := hm a ha
      have hne_a : f a ≠ a := hn a ha
      let T' := (T.erase a).erase (f a)
      have hT'_card : T'.card + 2 = T.card := by
        have hfa' : f a ∈ T.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
        rw [Finset.card_erase_of_mem hfa', Finset.card_erase_of_mem ha]
        have hge : 2 ≤ T.card := by
          have : ({a, f a} : Finset α) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          have := Finset.card_le_card this
          rw [Finset.card_pair hne_a.symm] at this; exact this
        omega
      have hm' : ∀ x ∈ T', f x ∈ T' := fun x hx => by
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨fun hfx => hx2.1 (by rw [← hi x hx2.2, hfx, hi a ha]),
          Finset.mem_erase.mpr ⟨fun hfx => hx1.1 (by rw [← hi x hx2.2, hfx]), hm x hx2.2⟩⟩
      have hev := ih T'.card (by omega) T' rfl hm'
        (fun x hx => hi x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        (fun x hx => hn x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      obtain ⟨m, hm_eq⟩ := hev
      exact ⟨m + 1, by omega⟩

/-- Per-simplex door count parity: `#{r | IsDoor c s r} ≡ (if... -/
private lemma card_doors_simplex_mod_two {n M : ℕ} (c : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (s : KuhnSimplex (n + 1) M) [DecidablePred (IsDoor c s)] [Decidable (IsPanchromatic c s)] :
    (Finset.univ.filter (fun r : Fin (n + 2) => IsDoor c s r)).card % 2 =
      if IsPanchromatic c s then 1 else 0 := by
  classical
  let col : Fin (n + 2) → Fin (n + 2) := fun r => c (s.vertex r)
  by_cases hp : IsPanchromatic c s
  · simp only [hp, ↓reduceIte]
    have hbij : Function.Bijective col := ⟨Finite.injective_iff_surjective.mpr hp, hp⟩
    obtain ⟨r₀, hr₀⟩ := hp (Fin.last (n + 1))
    have hfilt : Finset.univ.filter (fun r : Fin (n + 2) => IsDoor c s r) = {r₀} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hd
        by_contra hne
        have hlt : (col r).1 < n + 1 := by
          have : col r ≠ Fin.last (n + 1) := fun h => hne (hbij.1 (h.trans hr₀.symm))
          have h1 := (col r).2; have h2 : (col r).1 ≠ n + 1 := fun h => this (Fin.ext h); omega
        obtain ⟨t, htr, hct⟩ := hd ⟨(col r).1, hlt⟩
        exact htr (hbij.1 (hct.trans (Fin.ext rfl)))
      · rintro rfl k
        obtain ⟨t, ht⟩ := hp k.castSucc
        refine ⟨t, fun htr => ?_, ht⟩
        rw [htr, hr₀] at ht
        have := congrArg Fin.val ht; simp at this; omega
    rw [hfilt, Finset.card_singleton]
  · simp only [hp, ↓reduceIte]
    by_cases hall : ∀ k : Fin (n + 1), ∃ t : Fin (n + 2), col t = k.castSucc
    ·
      have hnolast : ∀ t : Fin (n + 2), col t ≠ Fin.last (n + 1) := fun t ht => hp fun y => by
        by_cases hy : y = Fin.last (n + 1)
        · exact ⟨t, ht.trans hy.symm⟩
        · have hlt : y.1 < n + 1 := by have := y.2; have : y.1 ≠ n + 1 := fun h => hy (Fin.ext h); omega
          obtain ⟨u, hu⟩ := hall ⟨y.1, hlt⟩
          exact ⟨u, hu.trans (Fin.ext rfl)⟩
      let col' : Fin (n + 2) → Fin (n + 1) := fun t =>
        ⟨(col t).1, by have := (col t).2; have hne : (col t).1 ≠ n + 1 := fun h => hnolast t (Fin.ext h); omega⟩
      have hsurj : Function.Surjective col' := fun k => by
        obtain ⟨t, ht⟩ := hall k; exact ⟨t, Fin.ext (by simp [col', ht])⟩
      let fib : Fin (n + 1) → Finset (Fin (n + 2)) := fun k => Finset.univ.filter (fun t => col' t = k)
      have hcard_sum : ∑ k : Fin (n + 1), (fib k).card = n + 2 := by
        have h := Finset.card_eq_sum_card_fiberwise (f := col') (s := (Finset.univ : Finset (Fin (n + 2))))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_fin] at h; exact h.symm
      have hpos : ∀ k : Fin (n + 1), 1 ≤ (fib k).card := fun k => by
        obtain ⟨t, ht⟩ := hsurj k
        exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
      have hex2 : ∃ k₀ : Fin (n + 1), (fib k₀).card = 2 ∧ ∀ k : Fin (n + 1), k ≠ k₀ → (fib k).card = 1 := by
        have hgt1 : ∃ k₀ : Fin (n + 1), 2 ≤ (fib k₀).card := by
          by_contra hall1; push Not at hall1
          have hle : ∑ k : Fin (n + 1), (fib k).card ≤ ∑ _k : Fin (n + 1), 1 :=
            Finset.sum_le_sum fun k _ => Nat.le_of_lt_succ (hall1 k)
          simp at hle; omega
        obtain ⟨k₀, hk₀⟩ := hgt1
        have hadd : (fib k₀).card + ∑ k ∈ Finset.univ.erase k₀, (fib k).card = n + 2 := by
          rw [Finset.add_sum_erase Finset.univ (fun k => (fib k).card) (Finset.mem_univ k₀)]; exact hcard_sum
        have hrest_ge : n ≤ ∑ k ∈ Finset.univ.erase k₀, (fib k).card := by
          have h1 := Finset.sum_le_sum (s := Finset.univ.erase k₀) (fun k _ => hpos k)
          simp at h1; exact h1
        have hk₀_eq : (fib k₀).card = 2 := by omega
        refine ⟨k₀, hk₀_eq, fun k hk => ?_⟩
        by_contra hne1
        have hge2 : 2 ≤ (fib k).card := by have := hpos k; omega
        have hk_mem : k ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
        have hsplit := Finset.add_sum_erase (Finset.univ.erase k₀) (fun j => (fib j).card) hk_mem
        have hrem_ge := Finset.sum_le_sum (s := (Finset.univ.erase k₀).erase k) (fun j _ => hpos j)
        simp [Finset.card_erase_of_mem hk_mem] at hrem_ge
        omega
      obtain ⟨k₀, hk₀_card, hk_other⟩ := hex2
      have hfilt : Finset.univ.filter (fun r : Fin (n + 2) => IsDoor c s r) = fib k₀ := by
        ext r; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hd
          by_contra hne
          obtain ⟨t, htr, hct⟩ := hd (col' r)
          have ht_in : t ∈ fib (col' r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ t, Fin.ext (by change (c (s.vertex t)).1 = (col' r).1; rw [hct]; rfl)⟩
          have hr_in : r ∈ fib (col' r) := Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩
          have h2 : 2 ≤ (fib (col' r)).card := by
            have : ({t, r} : Finset (Fin (n + 2))) ⊆ fib (col' r) := by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card this
            rw [Finset.card_pair htr] at this; exact this
          have := hk_other (col' r) hne; omega
        · intro hrk k
          by_cases hkk₀ : k = k₀
          · subst hkk₀
            have h1 : 0 < ((fib k).erase r).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrk⟩), hk₀_card]; omega
            obtain ⟨t, ht⟩ := Finset.card_pos.mp h1
            have ht' := Finset.mem_erase.mp ht
            exact ⟨t, ht'.1, Fin.ext (by have := (Finset.mem_filter.mp ht'.2).2; simpa [col'] using congrArg Fin.val this)⟩
          · obtain ⟨t, ht⟩ := hsurj k
            refine ⟨t, fun htr => hkk₀ (by rw [← ht, htr, hrk]), Fin.ext (by simpa [col'] using congrArg Fin.val ht)⟩
      rw [hfilt, hk₀_card]
    ·
      push Not at hall
      obtain ⟨k, hk⟩ := hall
      have hfilt : Finset.univ.filter (fun r : Fin (n + 2) => IsDoor c s r) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hd; obtain ⟨t, _, hct⟩ := hd k; exact hk t hct
      rw [hfilt, Finset.card_empty]

private def embedV (n M : ℕ) (w : Fin n → ℕ) (j : Fin (n + 1)) : ℕ :=
  if h : j.1 < n then w ⟨j.1, h⟩ else M

private def liftU (n M : ℕ) (hM : 1 ≤ M) (u : Fin n → Fin M) (j : Fin (n + 1)) : Fin M :=
  if h : j.1 < n then u ⟨j.1, h⟩ else ⟨M - 1, by omega⟩

private def liftPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun k := if h : k.1 = 0 then Fin.last n else (σ ⟨k.1 - 1, by omega⟩).castSucc
  invFun j := if h : j.1 < n then (σ.symm ⟨j.1, h⟩).succ else 0
  left_inv k := by
    dsimp only
    by_cases h0 : k.1 = 0
    · rw [dite_eq_left h0, dite_eq_right (by simp)]; exact Fin.ext h0.symm
    · rw [dite_eq_right h0]
      have h1 : (σ ⟨k.1 - 1, by omega⟩).castSucc.1 < n := (σ ⟨k.1 - 1, by omega⟩).2
      rw [dite_eq_left h1]; exact Fin.ext (by simp; omega)
  right_inv j := by
    dsimp only
    by_cases h1 : j.1 < n
    · rw [dite_eq_left h1, dite_eq_right (by simp)]
      exact Fin.ext (by simp)
    · rw [dite_eq_right h1, dite_eq_left (show (0 : Fin (n + 1)).1 = 0 from rfl)]
      exact Fin.ext (by have := j.2; simp; omega)

private def liftS {n M : ℕ} (hM : 1 ≤ M) (s : KuhnSimplex n M) : KuhnSimplex (n + 1) M where
  u := liftU n M hM s.u
  σ := liftPerm n s.σ
  hu_mono := fun i j hij => by
    unfold liftU; split_ifs with hi hj
    · exact s.hu_mono _ _ (show (⟨i.1, hi⟩ : Fin n) ≤ ⟨j.1, hj⟩ from hij)
    · have := (s.u ⟨i.1, hi⟩).2; dsimp only; omega
    · exfalso; have : i.1 ≤ j.1 := hij; omega
    · exact le_rfl
  hcompat := fun i j hij heq => by
    unfold liftU at heq; dsimp only [liftPerm, Equiv.coe_fn_symm_mk]
    split_ifs at heq with hi hj
    · simp only [hi, hj, ↓reduceDIte, Fin.val_succ]
      have := s.hcompat ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij heq; omega
    · simp only [hi, hj, ↓reduceDIte, Fin.val_zero, Fin.val_succ]; omega
    · exfalso; have : i.1 < j.1 := hij; omega
    · exfalso; have hi' := i.2; have hj' := j.2; have : i.1 < j.1 := hij; omega

private lemma liftS_vertex {n M : ℕ} (hM : 1 ≤ M) (s : KuhnSimplex n M) (t : Fin (n + 1)) :
    (liftS hM s).vertex t.succ = embedV n M (s.vertex t) := by
  funext j; unfold KuhnSimplex.vertex embedV liftS liftU liftPerm
  dsimp only [Fin.val_succ, Equiv.coe_fn_symm_mk]
  by_cases hj : j.1 < n
  · simp only [hj, ↓reduceDIte, Fin.val_succ, Nat.add_lt_add_iff_right]
  · simp only [hj, ↓reduceDIte, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]; omega

open Classical in
/-- **Kuhn–Sperner Odd-Parity Theorem (100% from scratch)** -/
theorem kuhn_sperner_odd :
    ∀ (n : ℕ) {M : ℕ} (_ : 1 ≤ M) (c : (Fin n → ℕ) → Fin (n + 1)),
      IsSpernerColoring n M c →
      Odd (Finset.univ.filter (fun s : KuhnSimplex n M => IsPanchromatic c s)).card := by
  intro n
  induction n with
  | zero =>
    intro M hM c _
    have huniq : Unique (KuhnSimplex 0 M) :=
      { default := ⟨Fin.elim0, 1, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        uniq := fun s => KuhnSimplex.ext (funext fun i => Fin.elim0 i) (Equiv.ext fun i => Fin.elim0 i) }
    have hall : Finset.univ.filter (fun s : KuhnSimplex 0 M => IsPanchromatic c s) = Finset.univ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro y; exact ⟨0, Fin.ext (by have := y.2; have := (c (s.vertex 0)).2; omega)⟩
    rw [hall, Finset.card_univ, Fintype.card_unique]
    exact ⟨0, rfl⟩
  | succ n ih =>
    intro M hM c hc
    let allDoors := (Finset.univ : Finset (KuhnSimplex (n + 1) M × Fin (n + 2))).filter
      (fun p => IsDoor c p.1 p.2)
    have hmod_pan : allDoors.card % 2 =
        (Finset.univ.filter (fun s : KuhnSimplex (n + 1) M => IsPanchromatic c s)).card % 2 := by
      have hcard_all : allDoors.card =
          ∑ s : KuhnSimplex (n + 1) M, (Finset.univ.filter (fun r : Fin (n + 2) => IsDoor c s r)).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := allDoors)
          (t := (Finset.univ : Finset (KuhnSimplex (n + 1) M))) (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hbij : allDoors.filter (fun p => p.1 = s) =
            (Finset.univ.filter (fun r : Fin (n + 2) => IsDoor c s r)).image (fun r => (s, r)) := by
          ext ⟨s', r⟩
          simp only [allDoors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨hd, hs⟩ => ⟨r, hs ▸ hd, hs.symm, rfl⟩,
            fun ⟨r', hd', hs, hr⟩ => ⟨hs ▸ hr ▸ hd', hs.symm⟩⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      rw [hcard_all, Finset.sum_nat_mod]
      have hpan_sum : (Finset.univ.filter (fun s : KuhnSimplex (n + 1) M => IsPanchromatic c s)).card =
          ∑ s : KuhnSimplex (n + 1) M, if IsPanchromatic c s then 1 else 0 := by
        rw [Finset.sum_boole]; simp
      rw [hpan_sum, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [card_doors_simplex_mod_two c s]
      split_ifs <;> rfl
    let intDoors := allDoors.filter (fun p => ¬ IsBdryFacet p.1 p.2)
    let topDoors := allDoors.filter (fun p => IsTopFace p.1 p.2)
    have hsplit_doors : allDoors.card = intDoors.card + topDoors.card := by
      have hdisj : Disjoint intDoors topDoors := Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_filter.mp h1).2 (Or.inl (Finset.mem_filter.mp h2).2)
      have hunion : allDoors = intDoors ∪ topDoors := by
        ext p; simp only [intDoors, topDoors, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          by_cases hbd : IsBdryFacet p.1 p.2
          · right
            refine ⟨hp, ?_⟩
            by_contra hnt
            exact not_isDoor_of_nonTop_bdry hc hbd hnt (Finset.mem_filter.mp hp).2
          · left; exact ⟨hp, hbd⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hint_even : Even intDoors.card := by
      let f : KuhnSimplex (n + 1) M × Fin (n + 2) → KuhnSimplex (n + 1) M × Fin (n + 2) := fun p =>
        if h : ¬ IsBdryFacet p.1 p.2 then kuhnPivot p.1 p.2 h else p
      refine even_card_of_fpf_involution intDoors f ?_ ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hdoor := (Finset.mem_filter.mp hp'.1).2
        dsimp only [f]; rw [dite_eq_left hp'.2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, kuhnPivot_isDoor p.1 p.2 hp'.2 hdoor⟩,
          kuhnPivot_not_bdry p.1 p.2 hp'.2⟩
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        dsimp only [f]; rw [dite_eq_left hp'.2, dite_eq_left (kuhnPivot_not_bdry p.1 p.2 hp'.2)]
        exact kuhnPivot_involutive p.1 p.2 hp'.2
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        dsimp only [f]; rw [dite_eq_left hp'.2]
        exact kuhnPivot_ne p.1 p.2 hp'.2
    let cBdry : (Fin n → ℕ) → Fin (n + 1) := fun w =>
      let col := c (embedV n M w)
      if h : col.1 < n + 1 then ⟨col.1, h⟩ else 0
    have hem_prop : ∀ w : Fin n → ℕ, Monotone w → (∀ j, w j ≤ M) →
        Monotone (embedV n M w) ∧ ∀ j, embedV n M w j ≤ M := fun w hm hle =>
      ⟨fun i j hij => by
        unfold embedV; split_ifs with hi hj
        · exact hm (show (⟨i.1, hi⟩ : Fin n) ≤ ⟨j.1, hj⟩ from hij)
        · exact hle _
        · exfalso; have : i.1 ≤ j.1 := hij; omega
        · exact le_rfl,
       fun j => by unfold embedV; split_ifs; exact hle _; exact le_rfl⟩
    have hcBdry_eq : ∀ w : Fin n → ℕ, Monotone w → (∀ j, w j ≤ M) →
        (cBdry w).castSucc = c (embedV n M w) := by
      intro w hm hle
      have ⟨hem_mono, hem_le⟩ := hem_prop w hm hle
      have hsp := hc (embedV n M w) hem_mono hem_le
      have hne_last : c (embedV n M w) ≠ Fin.last (n + 1) := by
        intro heq; rw [heq] at hsp; apply hsp; simp [bary, pad, embedV]
      have hlt : (c (embedV n M w)).1 < n + 1 := by
        have := (c (embedV n M w)).2; have : (c (embedV n M w)).1 ≠ n + 1 := fun h => hne_last (Fin.ext h); omega
      apply Fin.ext; dsimp only [cBdry, Fin.val_castSucc]; rw [dite_eq_left hlt]
    have hcBdry_sperner : IsSpernerColoring n M cBdry := by
      intro w hm hle
      have ⟨hem_mono, hem_le⟩ := hem_prop w hm hle
      have hsp := hc (embedV n M w) hem_mono hem_le
      rw [← hcBdry_eq w hm hle] at hsp
      have hpad_eq : ∀ k : Fin (n + 2), pad (n + 1) M (embedV n M w) k.castSucc = pad n M w k := fun k => by
        unfold pad embedV
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · by_cases hkn : k.1 ≤ n
          · have h1 : k.1 ≤ n + 1 := by omega
            have h2 : k.1 - 1 < n := by omega
            simp [hk0, hkn, h1, h2]
          · have hk_eq : k.1 = n + 1 := by have := k.2; omega
            simp [hk_eq]
      have hbary_eq : bary (n + 1) M (embedV n M w) (cBdry w).castSucc = bary n M w (cBdry w) := by
        unfold bary
        have hs : (cBdry w).castSucc.succ = (cBdry w).succ.castSucc := rfl
        rw [hs, hpad_eq (cBdry w).succ, hpad_eq (cBdry w).castSucc]
      rwa [← hbary_eq]
    have hcard_top : topDoors.card =
        (Finset.univ.filter (fun s : KuhnSimplex n M => IsPanchromatic cBdry s)).card := by
      have hbij : topDoors =
          (Finset.univ.filter (fun s : KuhnSimplex n M => IsPanchromatic cBdry s)).image
            (fun s => (liftS hM s, (0 : Fin (n + 2)))) := by
        ext ⟨S, r⟩
        simp only [topDoors, allDoors, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hdoor, htop⟩
          obtain ⟨hσ0, hu_last⟩ := topFace_sigma_zero htop
          have hr0 : r = 0 := Fin.ext htop.1
          let u₀ : Fin n → Fin M := fun j => S.u j.castSucc
          let σ₀ : Equiv.Perm (Fin n) :=
            { toFun := fun k => ⟨(S.σ k.succ).1, by
                have hne : S.σ k.succ ≠ Fin.last n := by
                  rw [← hσ0]; exact fun h => Fin.succ_ne_zero k (S.σ.injective h)
                have h1 := (S.σ k.succ).2; have h2 : (S.σ k.succ).1 ≠ n := fun h => hne (Fin.ext h); omega⟩
              invFun := fun j => ⟨(S.σ.symm j.castSucc).1 - 1, by
                have hne : S.σ.symm j.castSucc ≠ 0 := fun h => by
                  have := congrArg S.σ h; rw [Equiv.apply_symm_apply, hσ0] at this
                  have := congrArg Fin.val this; simp at this; omega
                have h1 := (S.σ.symm j.castSucc).2; have h2 : (S.σ.symm j.castSucc).1 ≠ 0 := fun h => hne (Fin.ext h); omega⟩
              left_inv := fun k => Fin.ext (by simp)
              right_inv := fun j => Fin.ext (by
                dsimp only
                have hne : (S.σ.symm j.castSucc).1 ≠ 0 := fun h => by
                  have h0 : S.σ.symm j.castSucc = 0 := Fin.ext h
                  have := congrArg S.σ h0; rw [Equiv.apply_symm_apply, hσ0] at this
                  have := congrArg Fin.val this; simp at this; omega
                have hsucc : (⟨(S.σ.symm j.castSucc).1 - 1, by omega⟩ : Fin n).succ = S.σ.symm j.castSucc :=
                  Fin.ext (by simp; omega)
                rw [hsucc, Equiv.apply_symm_apply]; rfl) }
          let s₀ : KuhnSimplex n M :=
            { u := u₀
              σ := σ₀
              hu_mono := fun i j hij => S.hu_mono _ _ hij
              hcompat := fun i j hij heq => by
                have hc' := S.hcompat i.castSucc j.castSucc hij heq
                have hne_i : (S.σ.symm i.castSucc).1 ≠ 0 := fun h => by
                  have h0 : S.σ.symm i.castSucc = 0 := Fin.ext h
                  have := congrArg S.σ h0; rw [Equiv.apply_symm_apply, hσ0] at this
                  have := congrArg Fin.val this; simp at this; omega
                have hne_j : (S.σ.symm j.castSucc).1 ≠ 0 := fun h => by
                  have h0 : S.σ.symm j.castSucc = 0 := Fin.ext h
                  have := congrArg S.σ h0; rw [Equiv.apply_symm_apply, hσ0] at this
                  have := congrArg Fin.val this; simp at this; omega
                dsimp only [σ₀, Equiv.coe_fn_symm_mk]; omega }
          have hlift_eq : liftS hM s₀ = S := by
            apply KuhnSimplex.ext
            · funext j; dsimp only [liftS, liftU, s₀, u₀]
              by_cases hj : j.1 < n
              · simp only [hj, ↓reduceDIte]; rfl
              · simp only [hj, ↓reduceDIte]
                have hj_last : j = Fin.last n := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
                subst hj_last; apply Fin.ext; dsimp only; omega
            · ext k; unfold liftS liftPerm s₀ σ₀
              dsimp only [Equiv.coe_fn_mk]
              by_cases hk0 : k.1 = 0
              · rw [dite_eq_left hk0]; have : k = 0 := Fin.ext hk0; subst this; exact congrArg Fin.val hσ0.symm
              · rw [dite_eq_right hk0]
                have hk_lt := k.2
                have hk_eq : (⟨k.1 - 1, by omega⟩ : Fin n).succ = k := Fin.ext (by simp; omega)
                change (S.σ (⟨k.1 - 1, by omega⟩ : Fin n).succ).1 = (S.σ k).1
                rw [hk_eq]
          refine ⟨s₀, ?_, hlift_eq, hr0.symm⟩
          intro k
          obtain ⟨t, htr, hct⟩ := hdoor k
          have ht0 : t.1 ≠ 0 := fun h => htr (Fin.ext (h.trans htop.1.symm))
          let t' : Fin (n + 1) := ⟨t.1 - 1, by have := t.2; omega⟩
          have ht_eq : t'.succ = t := Fin.ext (by simp [t']; omega)
          refine ⟨t', ?_⟩
          have hv : S.vertex t = embedV n M (s₀.vertex t') := by
            rw [← hlift_eq, ← ht_eq, liftS_vertex hM s₀ t']
          have hcb := hcBdry_eq (s₀.vertex t') (s₀.vertex_mono t') (s₀.vertex_le t')
          rw [← hv, hct] at hcb
          exact Fin.castSucc_injective _ hcb
        · rintro ⟨s, hpan, rfl, rfl⟩
          refine ⟨?_, rfl, by simp [liftS, liftPerm, liftU]; omega⟩
          intro k
          obtain ⟨t, ht⟩ := hpan k
          dsimp only at ht
          refine ⟨t.succ, Fin.succ_ne_zero t, ?_⟩
          rw [liftS_vertex hM s t, ← hcBdry_eq (s.vertex t) (s.vertex_mono t) (s.vertex_le t), ht]
      rw [hbij]
      apply Finset.card_image_of_injOn
      intro s₁ _ s₂ _ hEq
      have hS := congrArg Prod.fst hEq
      apply KuhnSimplex.ext
      · funext j
        have h := congrArg (fun S => S.u j.castSucc) hS
        simpa [liftS, liftU, j.2] using h
      · ext k
        have h := congrArg (fun S => (S.σ k.succ).1) hS
        simpa [liftS, liftPerm] using h
    have hodd_n := ih hM cBdry hcBdry_sperner
    obtain ⟨a, ha⟩ := hint_even
    obtain ⟨b, hb⟩ := hodd_n
    have hmod_eq : (Finset.univ.filter (fun s : KuhnSimplex (n + 1) M => IsPanchromatic c s)).card % 2 = 1 := by
      rw [← hmod_pan, hsplit_doors, hcard_top, ha, hb]; omega
    exact Nat.odd_iff.mpr hmod_eq

/-- Every Sperner coloring of `KuhnSimplex n M` (`M ≥ 1`) has... -/
theorem exists_panchromatic_kuhnSimplex {n M : ℕ} (hM : 1 ≤ M)
    (c : (Fin n → ℕ) → Fin (n + 1)) (hc : IsSpernerColoring n M c) :
    ∃ s : KuhnSimplex n M, IsPanchromatic c s := by
  classical
  have hodd := kuhn_sperner_odd n hM c hc
  have hpos : 0 < (Finset.univ.filter (fun s : KuhnSimplex n M => IsPanchromatic c s)).card := by
    obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

/-! ## Section 3: The KKM Theorem (1929) & Brouwer's Fixed-Point Theorem on `Δ^n` (1911) -/

/-- **Knaster–Kuratowski–Mazurkiewicz (KKM) Theorem (1929)** ... -/
theorem kkm_theorem {n : ℕ} (F : Fin (n + 1) → Set (Fin (n + 1) → ℝ))
    (hclosed : ∀ i, IsClosed (F i))
    (hcover : ∀ x ∈ Simplex n, ∃ i : Fin (n + 1), 0 < x i ∧ x ∈ F i) :
    ∃ x ∈ Simplex n, ∀ i : Fin (n + 1), x ∈ F i := by
  classical
  have hseq : ∀ k : ℕ, ∃ p : Fin (n + 1) → (Fin (n + 1) → ℝ),
      (∀ i, p i ∈ Simplex n) ∧
      (∀ i, p i ∈ F i) ∧
      (∀ i j l : Fin (n + 1), |p i l - p j l| ≤ 1 / ((k + 1 : ℕ) : ℝ)) := by
    intro k
    let M := k + 1
    let c : (Fin n → ℕ) → Fin (n + 1) := fun w =>
      if h : Monotone w ∧ ∀ j, w j ≤ M then
        (hcover (baryPoint n M w) (baryPoint_mem_simplex (by omega) h.1 h.2)).choose
      else 0
    have hc_sperner : IsSpernerColoring n M c := by
      intro w hm hle
      have hspec := (hcover (baryPoint n M w) (baryPoint_mem_simplex (by omega) hm hle)).choose_spec
      have hcw : c w = (hcover (baryPoint n M w) (baryPoint_mem_simplex (by omega) hm hle)).choose :=
        dite_eq_left ⟨hm, hle⟩
      rw [hcw]
      have hpos : 0 < baryPoint n M w (c w) := hcw ▸ hspec.1
      unfold baryPoint at hpos
      intro h0; rw [← hcw] at h0; rw [h0, Nat.cast_zero, zero_div] at hpos; linarith
    obtain ⟨s, hpan⟩ := exists_panchromatic_kuhnSimplex (by omega : 1 ≤ M) c hc_sperner
    let rOf : Fin (n + 1) → Fin (n + 1) := fun i => (hpan i).choose
    refine ⟨fun i => baryPoint n M (s.vertex (rOf i)),
      fun i => baryPoint_mem_simplex (by omega) (s.vertex_mono _) (s.vertex_le _),
      fun i => ?_,
      fun i j l => s.baryPoint_dist_le (by omega) (rOf i) (rOf j) l⟩
    have hcol : c (s.vertex (rOf i)) = i := (hpan i).choose_spec
    have hspec := (hcover (baryPoint n M (s.vertex (rOf i)))
      (baryPoint_mem_simplex (by omega) (s.vertex_mono _) (s.vertex_le _)))
    have hceq : c (s.vertex (rOf i)) = hspec.choose := dite_eq_left ⟨s.vertex_mono _, s.vertex_le _⟩
    exact (congrArg F (hceq.symm.trans hcol)) ▸ hspec.choose_spec.2
  choose p hp_simp hp_F hp_dist using hseq
  obtain ⟨x, hx_simp, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_simplex n).tendsto_subseq (fun k => hp_simp k 0)
  refine ⟨x, hx_simp, fun i => ?_⟩
  have hi_tend : Tendsto (fun k => p (φ k) i) atTop (nhds x) := by
    rw [tendsto_pi_nhds] at hφ_tend ⊢
    intro l
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h0 := Metric.tendsto_atTop.mp (hφ_tend l) (ε / 2) (by positivity)
    obtain ⟨K₁, hK₁⟩ := h0
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
    rw [Real.dist_eq] at h1 ⊢
    have h2 := hp_dist (φ k) i 0 l
    have hφ_ge : k ≤ φ k := hφ_mono.id_le k
    have hinv : 1 / ((φ k + 1 : ℕ) : ℝ) < ε / 2 := by
      have hbig : 2 / ε < ((φ k + 1 : ℕ) : ℝ) := by
        have hk2 : (K₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hk)
        have hfk : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hφ_ge
        push_cast; linarith
      have := (div_lt_iff₀ hε).mp hbig
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((φ k + 1 : ℕ) : ℝ))]; linarith
    have htri := abs_sub_le (p (φ k) i l) (p (φ k) 0 l) (x l)
    dsimp only [Function.comp_apply] at h1
    linarith
  exact (hclosed i).mem_of_tendsto hi_tend (Eventually.of_forall fun k => hp_F (φ k) i)

/-- **Brouwer's Fixed-Point Theorem on the Standard Simplex `... -/
theorem brouwer_fixed_point_simplex {n : ℕ} {f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hf_cont : ContinuousOn f (Simplex n)) (hf_maps : Set.MapsTo f (Simplex n) (Simplex n)) :
    ∃ x ∈ Simplex n, f x = x := by
  let F : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun i => {x ∈ Simplex n | f x i ≤ x i}
  have hclosed : ∀ i, IsClosed (F i) := fun i => by
    have hsub : IsClosed {x : Simplex n | f x.1 i ≤ x.1 i} :=
      isClosed_le ((continuous_apply i).comp_continuousOn hf_cont |>.domRestrict)
        ((continuous_apply i).continuousOn.domRestrict)
    have himg : F i = Subtype.val '' {x : Simplex n | f x.1 i ≤ x.1 i} := by
      ext x; simp only [F, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨hx, hle⟩ => ⟨hx, hle⟩, fun ⟨hx, hle⟩ => ⟨hx, hle⟩⟩
    rw [himg]
    have : CompactSpace (Simplex n) := isCompact_iff_compactSpace.mp (isCompact_simplex n)
    exact (hsub.isCompact.image continuous_subtype_val).isClosed
  have hcover : ∀ x ∈ Simplex n, ∃ i : Fin (n + 1), 0 < x i ∧ x ∈ F i := by
    intro x hx
    by_contra hnone; push Not at hnone
    have hgt : ∀ i : Fin (n + 1), 0 < x i → x i < f x i := fun i hi => by
      have hnot := hnone i hi
      simp only [F, Set.mem_ofPred_eq, hx, true_and, not_le] at hnot
      exact hnot
    have hfx := hf_maps hx
    classical
    let posS : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => 0 < x i)
    have hpos_ne : posS.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hx0 : ∀ i, x i = 0 := fun i => by
        have hnot : ¬ 0 < x i := fun h => by
          have : i ∈ posS := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        linarith [hx.1 i]
      have hsum0 : ∑ i : Fin (n + 1), x i = 0 := Finset.sum_eq_zero fun i _ => hx0 i
      linarith [hx.2]
    have hsum_x : ∑ i ∈ posS, x i = 1 := by
      rw [← hx.2]
      refine Finset.sum_subset (Finset.subset_univ posS) fun i _ hi => ?_
      have hnot : ¬ 0 < x i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      linarith [hx.1 i]
    have hstrict : ∑ i ∈ posS, x i < ∑ i ∈ posS, f x i :=
      Finset.sum_lt_sum_of_nonempty hpos_ne fun i hi => hgt i (Finset.mem_filter.mp hi).2
    have hfx_le : ∑ i ∈ posS, f x i ≤ ∑ i : Fin (n + 1), f x i :=
      Finset.sum_le_univ_sum_of_nonneg fun i => hfx.1 i
    linarith [hfx.2]
  obtain ⟨x, hx, hFx⟩ := kkm_theorem F hclosed hcover
  have hle : ∀ i, f x i ≤ x i := fun i => (hFx i).2
  have hfx := hf_maps hx
  refine ⟨x, hx, funext fun i => ?_⟩
  by_contra hne
  have hlt : f x i < x i := lt_of_le_of_ne (hle i) hne
  have hsum_lt : ∑ j : Fin (n + 1), f x j < ∑ j : Fin (n + 1), x j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
  linarith [hx.2, hfx.2]

end BrouwerKKMSimplex
