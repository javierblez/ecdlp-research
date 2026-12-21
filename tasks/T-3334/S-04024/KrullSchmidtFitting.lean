import Mathlib

/-!
# Fitting's Lemma (1934), Local Endomorphism Rings, & the Krull–Schmidt–Remak Theorem (1909/1925/1929)

A 100%-from-scratch Lean 4 + Mathlib formalization of the structure theory of finite-length modules
over arbitrary (possibly noncommutative) rings `R`:

1. **Fitting's Lemma (1934)** (`fitting_lemma`):
   For any Noetherian and Artinian `R`-module `M` and any endomorphism `f : Module.End R M`, there
   exists `n : ℕ` such that `M` splits internally as `LinearMap.ker (f ^ n) ⊕ LinearMap.range (f ^ n)`.
2. **Indecomposable Fitting Dichotomy & Local Endomorphism Ring** (`indecomposable_end_unit_or_nilpotent`,
   `indecomposable_end_add_nonunit`, `indecomposable_end_sum_unit`):
   Every endomorphism of a finite-length indecomposable module is either a unit (automorphism) or
   nilpotent; consequently `Module.End R M` is a local ring (non-units are closed under addition,
   and if a finite sum of endomorphisms is a unit then at least one summand is a unit).
3. **Finite Indecomposable Direct-Sum Existence** (`exists_indecomposable_decomp`):
   Every Noetherian and Artinian `R`-module decomposes as a finite internal direct sum of
   indecomposable submodules.
4. **Azumaya–Krull–Schmidt Exchange Lemma** (`krull_schmidt_exchange`) &
   **Krull–Schmidt–Remak Uniqueness Theorem (1909/1925/1929)** (`krull_schmidt_uniqueness`):
   Any two finite internal direct-sum decompositions `M = ⨁_{i : Fin m} A i = ⨁_{j : Fin n} B j`
   into indecomposable submodules have the same number of summands (`m = n`) and admit a bijection
   `e : Fin m ≃ Fin n` with `A i ≃ₗ[R] B (e i)` for every `i`.
-/

namespace KrullSchmidtFitting

/-! ## Section 1: Fitting's Lemma & Local Endomorphism Rings -/

section FittingLocal

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is **indecomposable** iff it is nontrivial and has no nontrivial complementary
    direct-sum decomposition `M = A ⊕ B`. -/
def IsIndecomposable (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ A B : Submodule R M, IsCompl A B → A = ⊥ ∨ B = ⊥

/-- Ascending chain of kernels `ker (f^k)` of an endomorphism `f`. -/
private lemma ker_pow_mono (f : Module.End R M) : Monotone (fun k : ℕ => LinearMap.ker (f ^ k)) := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [add_comm, pow_add]
  change (f ^ d) ((f ^ a) x) = 0
  rw [hx, map_zero]

/-- Descending chain of images `range (f^k)` of an endomorphism `f`. -/
private lemma range_pow_anti (f : Module.End R M) : Antitone (fun k : ℕ => LinearMap.range (f ^ k)) := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rintro y ⟨x, rfl⟩
  rw [pow_add]
  exact ⟨(f ^ d) x, rfl⟩

/-- **Fitting's Lemma (1934) (100% from scratch)**:
    For every Noetherian and Artinian `R`-module `M` and every endomorphism `f : Module.End R M`,
    there exists `n : ℕ` such that `IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n))`. -/
theorem fitting_lemma [IsNoetherian R M] [IsArtinian R M] (f : Module.End R M) :
    ∃ n : ℕ, 1 ≤ n ∧ IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) := by
  -- Ascending chain `ker (f^k)` stabilizes by Noetherianity (`WellFoundedGT`).
  have hker_stab : ∃ k₁ : ℕ, ∀ m : ℕ, k₁ ≤ m → LinearMap.ker (f ^ m) = LinearMap.ker (f ^ k₁) := by
    have hwf : WellFounded ((· > ·) : Submodule R M → Submodule R M → Prop) := wellFounded_gt
    obtain ⟨S, ⟨k₁, rfl⟩, hmax⟩ := hwf.has_min (Set.range (fun k => LinearMap.ker (f ^ k))) ⟨_, 0, rfl⟩
    refine ⟨k₁, fun m hm => le_antisymm ?_ (ker_pow_mono f hm)⟩
    by_contra hnot
    have hgt : LinearMap.ker (f ^ m) > LinearMap.ker (f ^ k₁) :=
      lt_of_le_of_ne (ker_pow_mono f hm) (fun heq => hnot (le_of_eq heq.symm))
    exact hmax _ ⟨m, rfl⟩ hgt
  -- Descending chain `range (f^k)` stabilizes by Artinianity (`WellFoundedLT`).
  have hrange_stab : ∃ k₂ : ℕ, ∀ m : ℕ, k₂ ≤ m → LinearMap.range (f ^ m) = LinearMap.range (f ^ k₂) := by
    have hwf : WellFounded ((· < ·) : Submodule R M → Submodule R M → Prop) := wellFounded_lt
    obtain ⟨S, ⟨k₂, rfl⟩, hmin⟩ := hwf.has_min (Set.range (fun k => LinearMap.range (f ^ k))) ⟨_, 0, rfl⟩
    refine ⟨k₂, fun m hm => le_antisymm (range_pow_anti f hm) ?_⟩
    by_contra hnot
    have hlt : LinearMap.range (f ^ m) < LinearMap.range (f ^ k₂) :=
      lt_of_le_of_ne (range_pow_anti f hm) (fun heq => hnot (le_of_eq heq.symm))
    exact hmin _ ⟨m, rfl⟩ hlt
  obtain ⟨k₁, hk₁⟩ := hker_stab
  obtain ⟨k₂, hk₂⟩ := hrange_stab
  let n := max 1 (max k₁ k₂)
  have hn1 : 1 ≤ n := le_max_left 1 _
  have hker_2n : LinearMap.ker (f ^ (n + n)) = LinearMap.ker (f ^ n) := by
    rw [hk₁ (n + n) (by omega), hk₁ n (le_trans (le_max_left _ _) (le_max_right _ _))]
  have hrange_2n : LinearMap.range (f ^ (n + n)) = LinearMap.range (f ^ n) := by
    rw [hk₂ (n + n) (by omega), hk₂ n (le_trans (le_max_right _ _) (le_max_right _ _))]
  refine ⟨n, hn1, ?_, ?_⟩
  · -- `Disjoint (ker (f^n)) (range (f^n))`
    rw [Submodule.disjoint_def]
    intro x hxk hxr
    obtain ⟨y, rfl⟩ := hxr
    have h2 : y ∈ LinearMap.ker (f ^ (n + n)) := by
      rw [LinearMap.mem_ker, pow_add]
      exact LinearMap.mem_ker.mp hxk
    rw [hker_2n, LinearMap.mem_ker] at h2
    exact h2
  · -- `codisjoint (ker (f^n)) (range (f^n))`, i.e., `ker (f^n) ⊔ range (f^n) = ⊤`
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hfx : (f ^ n) x ∈ LinearMap.range (f ^ (n + n)) := by
      rw [hrange_2n]; exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hfx
    have hker_mem : x - (f ^ n) y ∈ LinearMap.ker (f ^ n) := by
      rw [LinearMap.mem_ker, map_sub]
      have h1 : (f ^ n) ((f ^ n) y) = (f ^ (n + n)) y := by rw [pow_add]; rfl
      rw [h1, hy, sub_self]
    have hrange_mem : (f ^ n) y ∈ LinearMap.range (f ^ n) := ⟨y, rfl⟩
    have hsum : x = (x - (f ^ n) y) + (f ^ n) y := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hker_mem hrange_mem

/-- Helper: an endomorphism `f : Module.End R M` is a unit iff it is bijective. -/
lemma end_isUnit_iff_bijective (f : Module.End R M) : IsUnit f ↔ Function.Bijective f := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun x y h => ?_, fun y => ⟨u.inv y, ?_⟩⟩
    · have h1 := congrArg (fun z => u.inv z) h
      have h2 : (u.inv * u.val) x = (u.inv * u.val) y := h1
      simpa using h2
    · change (u.val * u.inv) y = y
      simp
  · intro hbij
    let e : M ≃ₗ[R] M := LinearEquiv.ofBijective f hbij
    refine ⟨⟨f, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · ext x; exact e.apply_symm_apply x
    · ext x; exact e.symm_apply_apply x

/-- **Indecomposable Fitting Dichotomy**:
    On a Noetherian and Artinian indecomposable `R`-module `M`, every endomorphism `f` is EITHER a
    unit (automorphism) OR nilpotent (`∃ n, f ^ n = 0`). -/
theorem indecomposable_end_unit_or_nilpotent [IsNoetherian R M] [IsArtinian R M]
    (hind : IsIndecomposable R M) (f : Module.End R M) :
    IsUnit f ∨ ∃ n : ℕ, f ^ n = 0 := by
  obtain ⟨n, hn1, hcompl⟩ := fitting_lemma f
  rcases hind.2 _ _ hcompl with hker0 | hrange0
  · -- `ker (f^n) = ⊥` and `range (f^n) = ⊤` with `n ≥ 1`: `f^n` is bijective, hence `f` is a unit!
    left
    have hrange_top : LinearMap.range (f ^ n) = ⊤ := by
      have := hcompl.sup_eq_top; rwa [hker0, bot_sup_eq] at this
    cases n with
    | zero => omega
    | succ k =>
      have hinj_fn : Function.Injective (f ^ (k + 1)) := LinearMap.ker_eq_bot.mp hker0
      have hsurj_fn : Function.Surjective (f ^ (k + 1)) := LinearMap.range_eq_top.mp hrange_top
      have hinj_f : Function.Injective f := by
        intro x y hxy
        apply hinj_fn
        rw [pow_succ]
        change (f ^ k) (f x) = (f ^ k) (f y)
        rw [hxy]
      have hsurj_f : Function.Surjective f := by
        intro y
        obtain ⟨x, hx⟩ := hsurj_fn y
        rw [pow_succ'] at hx
        exact ⟨(f ^ k) x, hx⟩
      exact (end_isUnit_iff_bijective f).mpr ⟨hinj_f, hsurj_f⟩
  · -- `range (f^n) = ⊥`: `f^n = 0`!
    right
    refine ⟨n, ?_⟩
    ext x
    have hx : (f ^ n) x ∈ (⊥ : Submodule R M) := hrange0 ▸ ⟨x, rfl⟩
    exact (Submodule.mem_bot R).mp hx

/-- **Local Endomorphism Ring Theorem (Fitting 1934)**:
    On a finite-length indecomposable `R`-module `M`, the non-units of `Module.End R M` form an
    additive subgroup (closed under `+`), making `Module.End R M` a local ring! -/
theorem indecomposable_end_add_nonunit [IsNoetherian R M] [IsArtinian R M]
    (hind : IsIndecomposable R M) {f g : Module.End R M}
    (hf : ¬ IsUnit f) (hg : ¬ IsUnit g) : ¬ IsUnit (f + g) := by
  intro hu
  obtain ⟨u, hufg⟩ := hu
  let a : Module.End R M := u.inv * f
  let b : Module.End R M := u.inv * g
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← mul_add, ← hufg]
    exact u.inv_val
  have ha_nonunit : ¬ IsUnit a := fun ha => hf (by
    have h1 : f = u.val * a := by dsimp only [a]; rw [← mul_assoc, u.val_inv, one_mul]
    rw [h1]; exact u.isUnit.mul ha)
  have hb_nonunit : ¬ IsUnit b := fun hb => hg (by
    have h1 : g = u.val * b := by dsimp only [b]; rw [← mul_assoc, u.val_inv, one_mul]
    rw [h1]; exact u.isUnit.mul hb)
  -- Since `a` is a non-unit, `a` is nilpotent (`a^k = 0`), so `b = 1 - a` has two-sided inverse `∑_{j < k} a^j`!
  obtain ⟨k, hak⟩ := (indecomposable_end_unit_or_nilpotent hind a).resolve_left ha_nonunit
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  let invB : Module.End R M := ∑ j ∈ Finset.range k, a ^ j
  have hmul_left : invB * b = 1 := by
    rw [hb_eq, mul_sub, mul_one]
    dsimp only [invB]
    rw [Finset.sum_mul]
    have h1 : ∑ j ∈ Finset.range k, a ^ j * a = ∑ j ∈ Finset.range k, a ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ => (pow_succ a j).symm
    rw [h1]
    have htel : ∀ m : ℕ, (∑ j ∈ Finset.range m, a ^ j) - (∑ j ∈ Finset.range m, a ^ (j + 1)) = 1 - a ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have : (∑ j ∈ Finset.range r, a ^ j + a ^ r) - (∑ j ∈ Finset.range r, a ^ (j + 1) + a ^ (r + 1)) =
            ((∑ j ∈ Finset.range r, a ^ j) - (∑ j ∈ Finset.range r, a ^ (j + 1))) + a ^ r - a ^ (r + 1) := by abel
        rw [this, ih]; abel
    rw [htel k, hak, sub_zero]
  have hmul_right : b * invB = 1 := by
    rw [hb_eq, sub_mul, one_mul]
    dsimp only [invB]
    rw [Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range k, a * a ^ j = ∑ j ∈ Finset.range k, a ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ => (pow_succ' a j).symm
    rw [h1]
    have htel : ∀ m : ℕ, (∑ j ∈ Finset.range m, a ^ j) - (∑ j ∈ Finset.range m, a ^ (j + 1)) = 1 - a ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have : (∑ j ∈ Finset.range r, a ^ j + a ^ r) - (∑ j ∈ Finset.range r, a ^ (j + 1) + a ^ (r + 1)) =
            ((∑ j ∈ Finset.range r, a ^ j) - (∑ j ∈ Finset.range r, a ^ (j + 1))) + a ^ r - a ^ (r + 1) := by abel
        rw [this, ih]; abel
    rw [htel k, hak, sub_zero]
  exact hb_nonunit ⟨⟨b, invB, hmul_right, hmul_left⟩, rfl⟩

/-- Finite-sum locality corollary: if a finite sum of endomorphisms of a finite-length indecomposable
    module is a unit, then at least one summand is a unit! -/
theorem indecomposable_end_sum_unit [IsNoetherian R M] [IsArtinian R M]
    (hind : IsIndecomposable R M) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Module.End R M) (hu : IsUnit (∑ i ∈ s, f i)) :
    ∃ i ∈ s, IsUnit (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at hu
    exfalso
    have hnt : Nontrivial (Module.End R M) := by
      obtain ⟨x, y, hxy⟩ := hind.1
      refine ⟨1, 0, fun h => hxy ?_⟩
      have hx := LinearMap.congr_fun h x
      have hy := LinearMap.congr_fun h y
      simp at hx hy; rw [hx, hy]
    exact not_isUnit_zero hu
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hu
    by_cases hfa : IsUnit (f a)
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · by_cases hfs : IsUnit (∑ i ∈ s, f i)
      · obtain ⟨i, hi, hfi⟩ := ih hfs
        exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
      · exact (indecomposable_end_add_nonunit hind hfa hfs hu).elim

/-! ## Section 2: Internal Direct Sums, Existence, & Krull–Schmidt–Remak Uniqueness (1925/1929) -/

/-- Internal finite direct-sum decomposition `M = ⨁_{i : Fin m} A i`:
    the submodules `A i` span `⊤` and each `A i` is disjoint from `⨆ j ≠ i, A j`. -/
def IsInternalDirectSum {m : ℕ} (A : Fin m → Submodule R M) : Prop :=
  (⨆ i : Fin m, A i) = ⊤ ∧ ∀ i : Fin m, Disjoint (A i) (⨆ (j : Fin m) (_ : j ≠ i), A j)

/-- Helper: every element `x : M` has a unique representation `x = ∑ i, v i` with `v i ∈ A i`. -/
lemma IsInternalDirectSum.existsUnique_repr {m : ℕ} {A : Fin m → Submodule R M}
    (hA : IsInternalDirectSum A) (x : M) :
    ∃! v : Fin m → M, (∀ i, v i ∈ A i) ∧ ∑ i : Fin m, v i = x := by
  -- Existence by induction on `s : Finset (Fin m)` for `x ∈ ⨆ i ∈ s, A i`.
  have hex_s : ∀ s : Finset (Fin m), ∀ y ∈ ⨆ i ∈ s, A i,
      ∃ v : Fin m → M, (∀ i, v i ∈ A i) ∧ (∀ i, i ∉ s → v i = 0) ∧ ∑ i ∈ s, v i = y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y hy
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hy
      exact ⟨fun _ => 0, fun _ => Submodule.zero_mem _, fun _ _ => rfl, by simp [hy]⟩
    | insert a s ha ih =>
      intro y hy
      rw [Finset.iSup_insert] at hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨v, hvA, hv0, hvsum⟩ := ih y₂ hy₂
      refine ⟨Function.update v a y₁, fun i => ?_, fun i hi => ?_, ?_⟩
      · by_cases hia : i = a
        · subst hia; simpa using hy₁
        · rw [Function.update_of_ne hia]; exact hvA i
      · have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne hia]; exact hv0 i his
      · rw [Finset.sum_insert ha, Function.update_self]
        congr 1
        have hsum : ∑ i ∈ s, Function.update v a y₁ i = ∑ i ∈ s, v i :=
          Finset.sum_congr rfl fun i hi =>
            Function.update_of_ne (show i ≠ a from fun h => ha (h ▸ hi)) y₁ v
        rw [hsum, hvsum]
  have hx_mem : x ∈ ⨆ i ∈ (Finset.univ : Finset (Fin m)), A i := by
    simp only [Finset.mem_univ, iSup_true, hA.1, Submodule.mem_top]
  obtain ⟨v, hvA, _, hvsum⟩ := hex_s Finset.univ x hx_mem
  refine ⟨v, ⟨hvA, hvsum⟩, ?_⟩
  intro w ⟨hwA, hwsum⟩
  funext i
  have hdiff : ∑ j : Fin m, (w j - v j) = 0 := by
    rw [Finset.sum_sub_distrib, hwsum, hvsum, sub_self]
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => w j - v j) (Finset.mem_univ i)
  have hwi : w i - v i = -(∑ j ∈ Finset.univ.erase i, (w j - v j)) := by
    rw [hdiff] at hsplit; exact eq_neg_of_add_eq_zero_left hsplit
  have hmem_i : w i - v i ∈ A i := Submodule.sub_mem _ (hwA i) (hvA i)
  have hmem_rest : w i - v i ∈ ⨆ (j : Fin m) (_ : j ≠ i), A j := by
    rw [hwi]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji (Submodule.sub_mem _ (hwA j) (hvA j)))
  have h0 : w i - v i = 0 := Submodule.disjoint_def.mp (hA.2 i) _ hmem_i hmem_rest
  exact sub_eq_zero.mp h0

/-- Canonical `i`-th linear projection `M →ₗ[R] A i` associated with an internal direct sum `A`. -/
noncomputable def IsInternalDirectSum.proj {m : ℕ} {A : Fin m → Submodule R M}
    (hA : IsInternalDirectSum A) (i : Fin m) : M →ₗ[R] A i where
  toFun x := ⟨(hA.existsUnique_repr x).choose i, (hA.existsUnique_repr x).choose_spec.1.1 i⟩
  map_add' x y := by
    apply Subtype.ext; dsimp only [Submodule.coe_add]
    have hx := (hA.existsUnique_repr x).choose_spec.1
    have hy := (hA.existsUnique_repr y).choose_spec.1
    have huniq := (hA.existsUnique_repr (x + y)).choose_spec.2
      (fun j => (hA.existsUnique_repr x).choose j + (hA.existsUnique_repr y).choose j)
      ⟨fun j => Submodule.add_mem _ (hx.1 j) (hy.1 j), by rw [Finset.sum_add_distrib, hx.2, hy.2]⟩
    exact (congrFun huniq i).symm
  map_smul' r x := by
    apply Subtype.ext; dsimp only [RingHom.id_apply, SetLike.val_smul]
    have hx := (hA.existsUnique_repr x).choose_spec.1
    have huniq := (hA.existsUnique_repr (r • x)).choose_spec.2
      (fun j => r • (hA.existsUnique_repr x).choose j)
      ⟨fun j => Submodule.smul_mem _ r (hx.1 j), by rw [← Finset.smul_sum, hx.2]⟩
    exact (congrFun huniq i).symm

lemma IsInternalDirectSum.sum_comp_proj {m : ℕ} {A : Fin m → Submodule R M}
    (hA : IsInternalDirectSum A) (x : M) :
    ∑ i : Fin m, ((hA.proj i x : A i) : M) = x :=
  (hA.existsUnique_repr x).choose_spec.1.2

lemma IsInternalDirectSum.proj_of_mem {m : ℕ} {A : Fin m → Submodule R M}
    (hA : IsInternalDirectSum A) (i : Fin m) (a : A i) :
    hA.proj i a.1 = a := by
  apply Subtype.ext
  have huniq := (hA.existsUnique_repr a.1).choose_spec.2
    (fun j => if j = i then a.1 else 0)
    ⟨fun j => by by_cases h : j = i; subst h; simp [a.2]; simp [h],
     by simp⟩
  have := congrFun huniq i
  change (hA.existsUnique_repr a.1).choose i = a.1
  simpa using this.symm

lemma IsInternalDirectSum.proj_of_mem_ne {m : ℕ} {A : Fin m → Submodule R M}
    (hA : IsInternalDirectSum A) {i j : Fin m} (hij : j ≠ i) (a : A j) :
    hA.proj i a.1 = 0 := by
  apply Subtype.ext
  have huniq := (hA.existsUnique_repr a.1).choose_spec.2
    (fun k => if k = j then a.1 else 0)
    ⟨fun k => by by_cases h : k = j; subst h; simp [a.2]; simp [h],
     by simp⟩
  have := congrFun huniq i
  change (hA.existsUnique_repr a.1).choose i = 0
  simpa [hij.symm] using this.symm

lemma IsInternalDirectSum.proj_eq_zero_iff {m : ℕ} {A : Fin m → Submodule R M}
    (hA : IsInternalDirectSum A) (i : Fin m) (x : M) :
    hA.proj i x = 0 ↔ x ∈ ⨆ (j : Fin m) (_ : j ≠ i), A j := by
  constructor
  · intro h0
    rw [← hA.sum_comp_proj x]
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => ((hA.proj j x : A j) : M)) (Finset.mem_univ i)
    rw [← hsplit, h0, Submodule.coe_zero, zero_add]
    refine Submodule.sum_mem _ fun j hj => ?_
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (hA.proj j x).2)
  · intro hx
    have hsum := hA.sum_comp_proj x
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => ((hA.proj j x : A j) : M)) (Finset.mem_univ i)
    rw [hsum] at hsplit
    have hrest : ∑ j ∈ Finset.univ.erase i, ((hA.proj j x : A j) : M) ∈ ⨆ (j : Fin m) (_ : j ≠ i), A j :=
      Submodule.sum_mem _ fun j hj =>
        Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (hA.proj j x).2)
    have hi_in : ((hA.proj i x : A i) : M) ∈ ⨆ (j : Fin m) (_ : j ≠ i), A j := by
      have : ((hA.proj i x : A i) : M) = x - ∑ j ∈ Finset.univ.erase i, ((hA.proj j x : A j) : M) :=
        eq_sub_of_add_eq hsplit
      rw [this]; exact Submodule.sub_mem _ hx hrest
    exact Subtype.ext (Submodule.disjoint_def.mp (hA.2 i) _ (hA.proj i x).2 hi_in)

/-- **Existence of Finite Indecomposable Decomposition** (Noetherian & Artinian -> Artinian alone suffices!):
    Every Artinian `R`-module `M` admits a finite internal direct-sum decomposition into
    indecomposable submodules. -/
theorem exists_indecomposable_decomp [IsArtinian R M] :
    ∃ (m : ℕ) (A : Fin m → Submodule R M),
      IsInternalDirectSum A ∧ ∀ i : Fin m, IsIndecomposable R (A i) := by
  -- Well-founded induction on `N : Submodule R M` using `WellFoundedLT (Submodule R M)`!
  suffices h : ∀ N : Submodule R M,
      ∃ (m : ℕ) (A : Fin m → Submodule R M),
        (⨆ i : Fin m, A i) = N ∧
        (∀ i : Fin m, Disjoint (A i) (⨆ (j : Fin m) (_ : j ≠ i), A j)) ∧
        (∀ i : Fin m, IsIndecomposable R (A i)) by
    obtain ⟨m, A, hsup, hdisj, hind⟩ := h ⊤
    exact ⟨m, A, ⟨hsup, hdisj⟩, hind⟩
  intro N
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    by_cases hbot : N = ⊥
    · subst hbot
      refine ⟨0, Fin.elim0, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      simp
    · by_cases hindN : IsIndecomposable R N
      · refine ⟨1, fun _ => N, ?_, ?_, fun _ => hindN⟩
        · simp
        · intro i
          have h0 : (⨆ (j : Fin 1) (_ : j ≠ i), N) = ⊥ := by
            simp only [iSup_eq_bot]
            intro j hj
            exact (hj (Subsingleton.elim j i)).elim
          rw [h0]; exact disjoint_bot_right
      · -- `N ≠ ⊥` and NOT indecomposable: splits as `N = P ⊔ Q` with `Disjoint P Q`, `P < N`, `Q < N`!
        have hnt : Nontrivial N := by
          have : ∃ x ∈ N, x ≠ (0 : M) := by
            by_contra hall; push Not at hall
            apply hbot; ext x; simp only [Submodule.mem_bot]
            exact ⟨fun hx => hall x hx, fun hx => hx ▸ N.zero_mem⟩
          obtain ⟨x, hxN, hx0⟩ := this
          exact ⟨⟨x, hxN⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩
        unfold IsIndecomposable at hindN
        push Not at hindN
        obtain ⟨P₀, Q₀, hcompl, hP0_ne, hQ0_ne⟩ := hindN hnt
        let P : Submodule R M := P₀.map N.subtype
        let Q : Submodule R M := Q₀.map N.subtype
        have hPQ_sup : P ⊔ Q = N := by
          dsimp only [P, Q]
          rw [← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
        have hPQ_disj : Disjoint P Q := by
          rw [Submodule.disjoint_def]
          rintro x ⟨⟨a, haN⟩, haP, rfl⟩ ⟨⟨b, hbN⟩, hbQ, hba⟩
          have hba' : b = a := hba
          subst hba'
          exact congrArg Subtype.val (Submodule.disjoint_def.mp hcompl.disjoint ⟨b, haN⟩ haP hbQ)
        have hP_ne_bot : P ≠ ⊥ := fun h => hP0_ne (by
          ext ⟨x, hxN⟩; simp only [Submodule.mem_bot]
          constructor
          · intro hxP
            have : x ∈ P := ⟨⟨x, hxN⟩, hxP, rfl⟩
            rw [h, Submodule.mem_bot] at this; exact Subtype.ext this
          · intro h0; rw [h0]; exact P₀.zero_mem)
        have hQ_ne_bot : Q ≠ ⊥ := fun h => hQ0_ne (by
          ext ⟨x, hxN⟩; simp only [Submodule.mem_bot]
          constructor
          · intro hxQ
            have : x ∈ Q := ⟨⟨x, hxN⟩, hxQ, rfl⟩
            rw [h, Submodule.mem_bot] at this; exact Subtype.ext this
          · intro h0; rw [h0]; exact Q₀.zero_mem)
        have hP_lt : P < N := lt_of_le_of_ne (hPQ_sup ▸ le_sup_left) fun hPN => by
          apply hQ_ne_bot
          rw [← inf_eq_right.mpr (hPQ_sup ▸ le_sup_right : Q ≤ N), ← hPN, hPQ_disj.eq_bot]
        have hQ_lt : Q < N := lt_of_le_of_ne (hPQ_sup ▸ le_sup_right) fun hQN => by
          apply hP_ne_bot
          rw [← inf_eq_left.mpr (hPQ_sup ▸ le_sup_left : P ≤ N), ← hQN, hPQ_disj.eq_bot]
        obtain ⟨m₁, A₁, hA₁_sup, hA₁_disj, hA₁_ind⟩ := ih P hP_lt
        obtain ⟨m₂, A₂, hA₂_sup, hA₂_disj, hA₂_ind⟩ := ih Q hQ_lt
        let A : Fin (m₁ + m₂) → Submodule R M := Fin.addCases A₁ A₂
        refine ⟨m₁ + m₂, A, ?_, ?_, ?_⟩
        · -- `⨆ i, A i = N`
          rw [← hPQ_sup, ← hA₁_sup, ← hA₂_sup]
          apply le_antisymm
          · refine iSup_le fun x => Fin.addCases (fun i => ?_) (fun j => ?_) x
            · dsimp only [A]; rw [Fin.addCases_left]; exact le_trans (le_iSup A₁ i) le_sup_left
            · dsimp only [A]; rw [Fin.addCases_right]; exact le_trans (le_iSup A₂ j) le_sup_right
          · refine sup_le (iSup_le fun i => ?_) (iSup_le fun j => ?_)
            · have : A (Fin.castAdd m₂ i) = A₁ i := Fin.addCases_left i
              rw [← this]; exact le_iSup A (Fin.castAdd m₂ i)
            · have : A (Fin.natAdd m₁ j) = A₂ j := Fin.addCases_right j
              rw [← this]; exact le_iSup A (Fin.natAdd m₁ j)
        · -- Pairwise independence of `A`
          intro x
          refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · dsimp only [A]; rw [Fin.addCases_left]
            have hrest_le : (⨆ (y : Fin (m₁ + m₂)) (_ : y ≠ Fin.castAdd m₂ i), A y) ≤
                (⨆ (i' : Fin m₁) (_ : i' ≠ i), A₁ i') ⊔ Q := by
              refine iSup₂_le fun y hy => ?_
              revert hy
              refine Fin.addCases (fun i' hne => ?_) (fun j' _ => ?_) y
              · dsimp only [A]; rw [Fin.addCases_left]
                have hi' : i' ≠ i := fun h => hne (congrArg (Fin.castAdd m₂) h)
                exact le_trans (le_iSup₂ (f := fun k (_ : k ≠ i) => A₁ k) i' hi') le_sup_left
              · dsimp only [A]; rw [Fin.addCases_right]
                exact le_trans (hA₂_sup ▸ le_iSup A₂ j') le_sup_right
            refine Disjoint.mono_right hrest_le ?_
            rw [Submodule.disjoint_def]
            intro v hv1 hv2
            obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hv2
            have hvP : u₁ + u₂ ∈ P := (hA₁_sup ▸ le_iSup A₁ i) hv1
            have hu₁P : u₁ ∈ P := (hA₁_sup ▸ iSup₂_le fun k _ => le_iSup A₁ k) hu₁
            have hu₂P : u₂ ∈ P := by
              have : u₂ = (u₁ + u₂) - u₁ := by abel
              rw [this]; exact Submodule.sub_mem P hvP hu₁P
            have hu₂0 : u₂ = 0 := Submodule.disjoint_def.mp hPQ_disj u₂ hu₂P hu₂
            rw [hu₂0, add_zero] at hv1 ⊢
            exact Submodule.disjoint_def.mp (hA₁_disj i) u₁ hv1 hu₁
          · dsimp only [A]; rw [Fin.addCases_right]
            have hrest_le : (⨆ (y : Fin (m₁ + m₂)) (_ : y ≠ Fin.natAdd m₁ j), A y) ≤
                P ⊔ (⨆ (j' : Fin m₂) (_ : j' ≠ j), A₂ j') := by
              refine iSup₂_le fun y hy => ?_
              revert hy
              refine Fin.addCases (fun i' _ => ?_) (fun j' hne => ?_) y
              · dsimp only [A]; rw [Fin.addCases_left]
                exact le_trans (hA₁_sup ▸ le_iSup A₁ i') le_sup_left
              · dsimp only [A]; rw [Fin.addCases_right]
                have hj' : j' ≠ j := fun h => hne (congrArg (Fin.natAdd m₁) h)
                exact le_trans (le_iSup₂ (f := fun k (_ : k ≠ j) => A₂ k) j' hj') le_sup_right
            refine Disjoint.mono_right hrest_le ?_
            rw [Submodule.disjoint_def]
            intro v hv1 hv2
            obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hv2
            have hvQ : u₁ + u₂ ∈ Q := (hA₂_sup ▸ le_iSup A₂ j) hv1
            have hu₂Q : u₂ ∈ Q := (hA₂_sup ▸ iSup₂_le fun k _ => le_iSup A₂ k) hu₂
            have hu₁Q : u₁ ∈ Q := by
              have : u₁ = (u₁ + u₂) - u₂ := by abel
              rw [this]; exact Submodule.sub_mem Q hvQ hu₂Q
            have hu₁0 : u₁ = 0 := Submodule.disjoint_def.mp hPQ_disj u₁ hu₁ hu₁Q
            rw [hu₁0, zero_add] at hv1 ⊢
            exact Submodule.disjoint_def.mp (hA₂_disj j) u₂ hv1 hu₂
        · intro x
          have htr : ∀ {S T : Submodule R M}, S = T → IsIndecomposable R S → IsIndecomposable R T :=
            fun {S T} h => by subst h; exact id
          refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · exact htr (show A₁ i = A (Fin.castAdd m₂ i) from by simp [A]) (hA₁_ind i)
          · exact htr (show A₂ j = A (Fin.natAdd m₁ j) from by simp [A]) (hA₂_ind j)

/-- **Azumaya–Krull–Schmidt Exchange Lemma (100% from scratch)**:
    Given two internal direct-sum decompositions `M = ⨁_{i : Fin (m+1)} A i = ⨁_{j : Fin n} B j`
    of a finite-length module `M` into indecomposable submodules, there exists `j₀ : Fin n` such that
    `A 0 ≃ₗ[R] B j₀` AND `M` decomposes as `A 0 ⊕ (⨆ j ≠ j₀, B j)`. -/
theorem krull_schmidt_exchange [IsNoetherian R M] [IsArtinian R M]
    {m n : ℕ} {A : Fin (m + 1) → Submodule R M} {B : Fin n → Submodule R M}
    (hA : IsInternalDirectSum A) (hB : IsInternalDirectSum B)
    (hA0_ind : IsIndecomposable R (A 0)) (hB_ind : ∀ j, IsIndecomposable R (B j)) :
    ∃ j₀ : Fin n,
      Nonempty (A 0 ≃ₗ[R] B j₀) ∧
      IsCompl (A 0) (⨆ (j : Fin n) (_ : j ≠ j₀), B j) := by
  -- For each `j : Fin n`, form `φ j : End_R(A 0) := π_{A 0} ∘ ι_{B j} ∘ π_{B j} ∘ ι_{A 0}`.
  let φ : Fin n → Module.End R (A 0) := fun j =>
    (hA.proj 0).comp ((B j).subtype.comp ((hB.proj j).comp (A 0).subtype))
  have hsum_one : ∑ j : Fin n, φ j = 1 := by
    ext ⟨a, ha⟩
    have hval : ((∑ j : Fin n, φ j) ⟨a, ha⟩ : A 0) = hA.proj 0 (∑ j : Fin n, ((hB.proj j a : B j) : M)) := by
      rw [LinearMap.sum_apply, map_sum]; rfl
    rw [hval, hB.sum_comp_proj a, hA.proj_of_mem 0 ⟨a, ha⟩]; rfl
  have hunit_sum : IsUnit (∑ j : Fin n, φ j) := by rw [hsum_one]; exact isUnit_one
  obtain ⟨j₀, _, hu_j₀⟩ := indecomposable_end_sum_unit hA0_ind Finset.univ φ hunit_sum
  obtain ⟨u, hu_eq⟩ := hu_j₀
  let α : A 0 →ₗ[R] B j₀ := (hB.proj j₀).comp (A 0).subtype
  let β : B j₀ →ₗ[R] A 0 := (hA.proj 0).comp (B j₀).subtype
  have hβα : β.comp α = u.val := hu_eq.symm
  let γ : B j₀ →ₗ[R] A 0 := u.inv.comp β
  have hγα : γ.comp α = LinearMap.id := by
    dsimp only [γ]
    rw [LinearMap.comp_assoc, hβα]
    exact u.inv_val
  -- `e = α ∘ γ : End_R(B j₀)` is idempotent, hence `B j₀ = ker e ⊕ range e`!
  let e : Module.End R (B j₀) := α.comp γ
  have he_idem : e.comp e = e := by
    dsimp only [e]
    calc (α.comp γ).comp (α.comp γ)
        = α.comp ((γ.comp α).comp γ) := by ext x; rfl
      _ = α.comp γ := by rw [hγα]; ext x; rfl
  have he_compl : IsCompl (LinearMap.ker e) (LinearMap.range e) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro y hyk ⟨z, rfl⟩
      have h1 : e (e z) = 0 := LinearMap.mem_ker.mp hyk
      have h2 : e (e z) = e z := LinearMap.congr_fun he_idem z
      rw [← h2, h1]
    · rw [codisjoint_iff, eq_top_iff]
      intro y _
      have hk : y - e y ∈ LinearMap.ker e := by
        rw [LinearMap.mem_ker, map_sub]
        have h2 : e (e y) = e y := LinearMap.congr_fun he_idem y
        rw [h2, sub_self]
      have hr : e y ∈ LinearMap.range e := ⟨y, rfl⟩
      have hsum : y = (y - e y) + e y := by abel
      rw [hsum]; exact Submodule.add_mem_sup hk hr
  have hα_inj : Function.Injective α := by
    intro a₁ a₂ h
    have h1 := congrArg γ h
    have l1 : γ (α a₁) = a₁ := LinearMap.congr_fun hγα a₁
    have l2 : γ (α a₂) = a₂ := LinearMap.congr_fun hγα a₂
    rw [l1, l2] at h1; exact h1
  have hrange_ne_bot : LinearMap.range e ≠ ⊥ := by
    intro hbot
    obtain ⟨a₁, a₂, hne⟩ := hA0_ind.1
    have ha_ne : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
    have hα_ne : α (a₁ - a₂) ≠ 0 := fun h => ha_ne (hα_inj (h.trans (map_zero α).symm))
    have hmem : e (α (a₁ - a₂)) ∈ (⊥ : Submodule R (B j₀)) := hbot ▸ ⟨α (a₁ - a₂), rfl⟩
    rw [Submodule.mem_bot] at hmem
    have heα : e (α (a₁ - a₂)) = α (a₁ - a₂) := by
      dsimp only [e]; change α ((γ.comp α) (a₁ - a₂)) = α (a₁ - a₂); rw [hγα]; rfl
    exact hα_ne (heα ▸ hmem)
  have hker_bot : LinearMap.ker e = ⊥ := (hB_ind j₀).2 _ _ he_compl |>.resolve_right hrange_ne_bot
  have hrange_top : LinearMap.range e = ⊤ := by
    have := he_compl.sup_eq_top; rwa [hker_bot, bot_sup_eq] at this
  have hα_surj : Function.Surjective α := by
    intro b
    have hb : b ∈ LinearMap.range e := hrange_top ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := hb
    exact ⟨γ y, hy⟩
  refine ⟨j₀, ⟨LinearEquiv.ofBijective α ⟨hα_inj, hα_surj⟩⟩, ?_, ?_⟩
  · -- `Disjoint (A 0) (⨆ j ≠ j₀, B j)`
    rw [Submodule.disjoint_def]
    intro x hxA hxRest
    have h0 : hB.proj j₀ x = 0 := (hB.proj_eq_zero_iff j₀ x).mpr hxRest
    have ha0 : α ⟨x, hxA⟩ = 0 := h0
    exact congrArg Subtype.val (hα_inj (ha0.trans (map_zero α).symm))
  · -- `A 0 ⊔ (⨆ j ≠ j₀, B j) = ⊤`
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨a, ha⟩ := hα_surj (hB.proj j₀ x)
    have hdiff_mem : x - a.1 ∈ ⨆ (j : Fin n) (_ : j ≠ j₀), B j := by
      rw [← hB.proj_eq_zero_iff j₀, map_sub]
      change hB.proj j₀ x - α a = 0
      rw [ha, sub_self]
    have hsum : x = a.1 + (x - a.1) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup a.2 hdiff_mem

/-- Helper: quotienting `M` by `A 0` maps the complementary summands `A 1, …, A m` (and likewise
    `B j` for `j ≠ j₀`) isomorphically to an internal direct sum of `M ⧸ A 0`. -/
private lemma quotient_direct_sum {k : ℕ} {P : Submodule R M} {C : Fin k → Submodule R M}
    (hcompl : IsCompl P (⨆ i : Fin k, C i))
    (hindep : ∀ i : Fin k, Disjoint (C i) (⨆ (j : Fin k) (_ : j ≠ i), C j)) :
    let q := P.mkQ
    IsInternalDirectSum (fun i => (C i).map q) ∧
    ∀ i : Fin k, Nonempty (C i ≃ₗ[R] ((C i).map q : Submodule R (M ⧸ P))) := by
  intro q
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- `⨆ i, (C i).map q = ⊤`
    rw [← Submodule.map_iSup]
    rw [eq_top_iff]
    rintro y _
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P y
    have hx : x ∈ P ⊔ (⨆ i : Fin k, C i) := hcompl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨p, hp, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨c, hc, ?_⟩
    change q c = q (p + c)
    dsimp only [q]
    rw [map_add]
    simp only [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hp, zero_add]
  · -- Independence of `(C i).map q`
    intro i
    rw [Submodule.disjoint_def]
    rintro y ⟨c₁, hc₁, rfl⟩ hy2
    simp only [← Submodule.map_iSup] at hy2
    obtain ⟨c₂, hc₂, hqeq⟩ := hy2
    have hdiff_P : c₂ - c₁ ∈ P := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hqeq, sub_self]
    have hdiff_C : c₂ - c₁ ∈ ⨆ j : Fin k, C j :=
      Submodule.sub_mem _ (iSup₂_le (fun j _ => le_iSup C j) hc₂) (le_iSup C i hc₁)
    have hdiff0 : c₂ - c₁ = 0 := Submodule.disjoint_def.mp hcompl.disjoint _ hdiff_P hdiff_C
    have hc_eq : c₁ = c₂ := (sub_eq_zero.mp hdiff0).symm
    subst hc_eq
    have hc10 : c₁ = 0 := Submodule.disjoint_def.mp (hindep i) _ hc₁ hc₂
    rw [hc10, map_zero]
  · -- `C i ≃ₗ[R] (C i).map q`
    intro i
    let f : C i →ₗ[R] ((C i).map q : Submodule R (M ⧸ P)) :=
      { toFun := fun x => ⟨q x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add q x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul q r x.1) }
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hq0 : q (x.1 - y.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have hmemP : x.1 - y.1 ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hq0
      have hmemC : x.1 - y.1 ∈ ⨆ j : Fin k, C j :=
        le_iSup C i (Submodule.sub_mem (C i) x.2 y.2)
      exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hcompl.disjoint _ hmemP hmemC))
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, ⟨c, hc, rfl⟩⟩
      exact ⟨⟨c, hc⟩, rfl⟩
    exact ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩⟩

/-- Transfer indecomposability across a linear equivalence `N₁ ≃ₗ[R] N₂`. -/
private lemma isIndecomposable_of_equiv {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ ≃ₗ[R] N₂) (h : IsIndecomposable R N₁) :
    IsIndecomposable R N₂ := by
  obtain ⟨x₁, x₂, hx12⟩ := h.1
  refine ⟨⟨e x₁, e x₂, fun he => hx12 (e.injective he)⟩, fun A B hcompl => ?_⟩
  let A' := A.comap e.toLinearMap
  let B' := B.comap e.toLinearMap
  have hcompl' : IsCompl A' B' := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxA hxB
      exact e.injective (by rw [map_zero]; exact Submodule.disjoint_def.mp hcompl.disjoint (e x) hxA hxB)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hex : e x ∈ A ⊔ B := hcompl.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hex
      have hsum : x = e.symm a + e.symm b := by
        apply e.injective; rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hab]
      rw [hsum]
      exact Submodule.add_mem_sup
        (show e (e.symm a) ∈ A by rwa [e.apply_symm_apply])
        (show e (e.symm b) ∈ B by rwa [e.apply_symm_apply])
  rcases h.2 A' B' hcompl' with hA' | hB'
  · left; ext y; simp only [Submodule.mem_bot]
    constructor
    · intro hy
      have : e.symm y ∈ A' := by change e (e.symm y) ∈ A; rwa [e.apply_symm_apply]
      rw [hA', Submodule.mem_bot] at this
      have := congrArg e this; simpa using this
    · intro hy; rw [hy]; exact A.zero_mem
  · right; ext y; simp only [Submodule.mem_bot]
    constructor
    · intro hy
      have : e.symm y ∈ B' := by change e (e.symm y) ∈ B; rwa [e.apply_symm_apply]
      rw [hB', Submodule.mem_bot] at this
      have := congrArg e this; simpa using this
    · intro hy; rw [hy]; exact B.zero_mem

/-- **The Krull–Schmidt–Remak Uniqueness Theorem (1909/1925/1929) (100% from scratch)**:
    Let `M` be any Noetherian and Artinian `R`-module over an arbitrary ring `R`. If
    `M = ⨁_{i : Fin m} A i = ⨁_{j : Fin n} B j` are two finite internal direct-sum decompositions
    into indecomposable submodules, then `m = n` and there exists a bijection `e : Fin m ≃ Fin n`
    such that `A i ≃ₗ[R] B (e i)` for every `i : Fin m`. -/
theorem krull_schmidt_uniqueness :
    ∀ (m : ℕ) {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
      {n : ℕ} (A : Fin m → Submodule R M) (B : Fin n → Submodule R M),
      IsInternalDirectSum A → IsInternalDirectSum B →
      (∀ i, IsIndecomposable R (A i)) → (∀ j, IsIndecomposable R (B j)) →
      m = n ∧ ∃ e : Fin m ≃ Fin n, ∀ i : Fin m, Nonempty (A i ≃ₗ[R] B (e i)) := by
  intro m
  induction m with
  | zero =>
    intro M _ _ _ _ n A B hA hB _ hB_ind
    have hMbot : (⊤ : Submodule R M) = ⊥ := by
      rw [← hA.1]; simp
    cases n with
    | zero => exact ⟨rfl, Equiv.refl _, fun i => Fin.elim0 i⟩
    | succ k =>
      exfalso
      obtain ⟨x, y, hxy⟩ := (hB_ind 0).1
      have hx : x.1 = 0 := (Submodule.mem_bot R).mp (hMbot ▸ Submodule.mem_top)
      have hy : y.1 = 0 := (Submodule.mem_bot R).mp (hMbot ▸ Submodule.mem_top)
      exact hxy (Subtype.ext (hx.trans hy.symm))
  | succ m ih =>
    intro M _ _ _ _ n A B hA hB hA_ind hB_ind
    obtain ⟨j₀, ⟨e0⟩, hcomplB⟩ := krull_schmidt_exchange hA hB (hA_ind 0) hB_ind
    cases n with
    | zero => exact Fin.elim0 j₀
    | succ k =>
      -- Build the remaining `m`-family `A'` on `Fin m` and `k`-family `B'` on `Fin k`!
      let A' : Fin m → Submodule R M := fun i => A i.succ
      let B' : Fin k → Submodule R M := fun j => B (j₀.succAbove j)
      have hA_rest_eq : (⨆ (i : Fin (m + 1)) (_ : i ≠ 0), A i) = ⨆ i : Fin m, A' i := by
        apply le_antisymm
        · refine iSup₂_le fun i hi => ?_
          obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
          exact le_iSup A' i'
        · exact iSup_le fun i => le_iSup₂ (f := fun t (_ : t ≠ 0) => A t) i.succ (Fin.succ_ne_zero i)
      have hB_rest_eq : (⨆ (j : Fin (k + 1)) (_ : j ≠ j₀), B j) = ⨆ j : Fin k, B' j := by
        apply le_antisymm
        · refine iSup₂_le fun j hj => ?_
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
          exact le_iSup B' j'
        · exact iSup_le fun j => le_iSup₂ (f := fun t (_ : t ≠ j₀) => B t) (j₀.succAbove j) (Fin.succAbove_ne j₀ j)
      have hcomplA : IsCompl (A 0) (⨆ i : Fin m, A' i) := by
        rw [← hA_rest_eq]
        refine ⟨hA.2 0, ?_⟩
        rw [codisjoint_iff, ← hA.1]
        refine le_antisymm (sup_le (le_iSup A 0) (iSup₂_le fun i _ => le_iSup A i)) (iSup_le fun i => ?_)
        by_cases hi0 : i = 0
        · subst hi0; exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun t (_ : t ≠ 0) => A t) i hi0) le_sup_right
      have hcomplB' : IsCompl (A 0) (⨆ j : Fin k, B' j) := hB_rest_eq ▸ hcomplB
      have hA'_indep : ∀ i : Fin m, Disjoint (A' i) (⨆ (t : Fin m) (_ : t ≠ i), A' t) := fun i => by
        refine Disjoint.mono_right ?_ (hA.2 i.succ)
        refine iSup₂_le fun t ht => le_iSup₂ (f := fun s (_ : s ≠ i.succ) => A s) t.succ (fun h => ht (Fin.succ_injective _ h))
      have hB'_indep : ∀ j : Fin k, Disjoint (B' j) (⨆ (t : Fin k) (_ : t ≠ j), B' t) := fun j => by
        refine Disjoint.mono_right ?_ (hB.2 (j₀.succAbove j))
        refine iSup₂_le fun t ht => le_iSup₂ (f := fun s (_ : s ≠ j₀.succAbove j) => B s) (j₀.succAbove t)
          (fun h => ht (Fin.succAbove_right_injective h))
      obtain ⟨hQA_ds, hQA_eq⟩ := quotient_direct_sum hcomplA hA'_indep
      obtain ⟨hQB_ds, hQB_eq⟩ := quotient_direct_sum hcomplB' hB'_indep
      have hQA_ind : ∀ i : Fin m, IsIndecomposable R ((A' i).map (A 0).mkQ) := fun i =>
        isIndecomposable_of_equiv (hQA_eq i).some (hA_ind i.succ)
      have hQB_ind : ∀ j : Fin k, IsIndecomposable R ((B' j).map (A 0).mkQ) := fun j =>
        isIndecomposable_of_equiv (hQB_eq j).some (hB_ind (j₀.succAbove j))
      obtain ⟨hmk, e', he'⟩ := ih (M := M ⧸ A 0) (fun i => (A' i).map (A 0).mkQ)
        (fun j => (B' j).map (A 0).mkQ) hQA_ds hQB_ds hQA_ind hQB_ind
      -- Assemble the bijection `e : Fin (m + 1) ≃ Fin (k + 1)` sending `0 ↦ j₀` and `i.succ ↦ j₀.succAbove (e' i)`!
      let eB : Fin (k + 1) ≃ Option (Fin k) :=
        { toFun := fun j => if h : j = j₀ then none else some (Fin.exists_succAbove_eq h).choose
          invFun := fun o => match o with | none => j₀ | some t => j₀.succAbove t
          left_inv := fun j => by
            by_cases h : j = j₀
            · simp [h]
            · simp only [h, ↓reduceDIte]
              exact (Fin.exists_succAbove_eq h).choose_spec
          right_inv := fun o => by
            cases o with
            | none => simp
            | some t =>
              have hne : j₀.succAbove t ≠ j₀ := Fin.succAbove_ne j₀ t
              simp only [hne, ↓reduceDIte]
              congr 1
              exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec }
      let eA : Fin (m + 1) ≃ Option (Fin m) :=
        { toFun := fun i => if h : i = 0 then none else some (Fin.exists_succ_eq.mpr h).choose
          invFun := fun o => match o with | none => 0 | some i => i.succ
          left_inv := fun i => by
            by_cases h : i = 0
            · simp [h]
            · simp only [h, ↓reduceDIte]
              exact (Fin.exists_succ_eq.mpr h).choose_spec
          right_inv := fun o => by
            cases o with
            | none => simp
            | some i =>
              have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
              simp only [hne, ↓reduceDIte]
              congr 1
              exact Fin.succ_injective _ (Fin.exists_succ_eq.mpr hne).choose_spec }
      let e : Fin (m + 1) ≃ Fin (k + 1) := eA.trans ((Equiv.optionCongr e').trans eB.symm)
      refine ⟨congrArg Nat.succ hmk, e, fun i => ?_⟩
      by_cases hi0 : i = 0
      · subst hi0
        have he0 : e 0 = j₀ := by simp [e, eA, eB]
        rw [he0]; exact ⟨e0⟩
      · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
        have hei : e i'.succ = j₀.succAbove (e' i') := by
          have hne : i'.succ ≠ 0 := Fin.succ_ne_zero i'
          simp [e, eA, eB, hne]
        rw [hei]
        exact ⟨((hQA_eq i').some.trans (he' i').some).trans (hQB_eq (e' i')).some.symm⟩

end FittingLocal

end KrullSchmidtFitting
