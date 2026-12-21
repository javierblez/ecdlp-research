import Mathlib

/-!
# Transposition Cycle Splitting, Combinatorial Planar Maps, Duality, & Euler's Polyhedral Formula (1752)

A 100%-from-scratch Lean 4 + Mathlib formalization of permutation cycle splitting, half-edge
rotation-system combinatorial maps, map duality, Euler's Polyhedral Formula `V + F = E + 2`,
and Kuratowski non-planarity of `K₅` and `K_{3,3}`:

1. **Transposition Cycle-Count Theorem** (`SameCycle`, `numCycles`, `numCycles_conj`,
   `numCycles_mul_swap_same`, `numCycles_mul_swap_diff`): Exact `+1` / `-1` cycle-count change
   under multiplication by any transposition `Equiv.swap a b`.
2. **Combinatorial Planar Maps & Exact Euler Formula (`V + F = E + 2`)** (`CombMap`,
   `two_mul_numE`, `attachLeaf_deltas`, `addFaceChord_deltas`, `IsPlanarMap`,
   `euler_formula_planarMap`): Half-edge rotation systems proving leaf attachment
   (`ΔV=+1, ΔE=+1, ΔF=0`) and same-face chord addition (`ΔV=0, ΔE=+1, ΔF=+1`) preserve `V + F = E + 2`.
3. **Planar Map Duality** (`dualMap`, `dualMap_numV`, `dualMap_numE`, `dualMap_numF`,
   `dualMap_euler`): Exact combinatorial dual swapping vertices and faces (`V* = F, E* = E, F* = V`).
4. **Planar Edge Bounds & Kuratowski Non-Planarity** (`face_girth_bound`, `planar_edge_bound`,
   `planar_triangle_free_edge_bound`, `K5_not_planar`, `K33_not_planar`): `E + 6 ≤ 3V`,
   triangle-free `E + 4 ≤ 2V`, and explicit non-planarity of `K₅` and `K_{3,3}`.
-/

namespace CombinatorialEulerMap

/-! ## Section 1: Permutation Cycle Count & Transposition Cycle-Split Theorem -/

section CycleSplit

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Two elements lie in the same cycle of `π : Equiv.Perm D` iff `(π ^ z) a = b` for some `z : ℤ`. -/
def SameCycle (π : Equiv.Perm D) (a b : D) : Prop :=
  ∃ z : ℤ, (π ^ z) a = b

omit [Fintype D] [DecidableEq D] in
lemma sameCycle_refl (π : Equiv.Perm D) (a : D) : SameCycle π a a :=
  ⟨0, by simp⟩

omit [Fintype D] [DecidableEq D] in
lemma sameCycle_symm {π : Equiv.Perm D} {a b : D} (h : SameCycle π a b) : SameCycle π b a := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨-z, ?_⟩
  change ((π ^ (-z)) * (π ^ z)) a = a
  rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl

omit [Fintype D] [DecidableEq D] in
lemma sameCycle_trans {π : Equiv.Perm D} {a b c : D}
    (h1 : SameCycle π a b) (h2 : SameCycle π b c) : SameCycle π a c := by
  obtain ⟨z₁, rfl⟩ := h1
  obtain ⟨z₂, rfl⟩ := h2
  refine ⟨z₂ + z₁, ?_⟩
  rw [zpow_add]; rfl

private lemma pow_succ_apply {E : Type*} (e : Equiv.Perm E) (k : ℕ) (x : E) :
    (e ^ (k + 1)) x = e ((e ^ k) x) := by
  rw [pow_succ']; rfl

private lemma zpow_succ_apply {E : Type*} (e : Equiv.Perm E) (k : ℤ) (x : E) :
    (e ^ (k + 1)) x = e ((e ^ k) x) := by
  rw [add_comm k 1, zpow_add, zpow_one]; rfl

private lemma zpow_pred_apply {E : Type*} (e : Equiv.Perm E) (k : ℤ) (x : E) :
    e ((e ^ (k - 1)) x) = (e ^ k) x := by
  have h := zpow_succ_apply e (k - 1) x
  rw [sub_add_cancel] at h
  exact h.symm

omit [DecidableEq D] in
/-- Natural-number characterization of `SameCycle` on a finite type. -/
lemma sameCycle_iff_exists_nat_pos (π : Equiv.Perm D) (a b : D) :
    SameCycle π a b ↔ ∃ k : ℕ, 1 ≤ k ∧ (π ^ k) a = b := by
  have hord : 0 < orderOf π := orderOf_pos π
  constructor
  · rintro ⟨z, rfl⟩
    let m : ℕ := orderOf π
    have hm : 0 < m := hord
    let r : ℕ := (z % (m : ℤ)).toNat
    have hr_lt : r < m := by
      have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
      have h2 : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z (by omega)
      omega
    have hmod : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    have hz_eq : z = (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) := by
      rw [hmod, Int.mul_ediv_add_emod]
    have hpow_m : (π ^ (m : ℤ)) = 1 := by
      rw [zpow_natCast]; exact pow_orderOf_eq_one π
    have hpow_z : π ^ z = π ^ r := by
      rw [hz_eq, zpow_add, zpow_mul, hpow_m, one_zpow, one_mul, zpow_natCast]
    refine ⟨r + m, by omega, ?_⟩
    rw [pow_add, pow_orderOf_eq_one, mul_one, ← hpow_z]
  · rintro ⟨k, _, rfl⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast]⟩

/-- Setoid of `π`-cycles on `D`. -/
def cycleSetoid (π : Equiv.Perm D) : Setoid D where
  r := SameCycle π
  iseqv := ⟨sameCycle_refl π, fun h => sameCycle_symm h, fun h1 h2 => sameCycle_trans h1 h2⟩

/-- Number of disjoint cycles of a permutation `π : Equiv.Perm D`. -/
noncomputable def numCycles (π : Equiv.Perm D) : ℕ := by
  classical
  exact Fintype.card (Quotient (cycleSetoid π))

/-- Conjugation preserves `SameCycle` and `numCycles`. -/
lemma numCycles_conj (π σ : Equiv.Perm D) : numCycles (σ * π * σ⁻¹) = numCycles π := by
  classical
  unfold numCycles
  have hpow : ∀ z : ℤ, (σ * π * σ⁻¹) ^ z = σ * (π ^ z) * σ⁻¹ := fun z => by
    rw [conj_zpow]
  have hiff : ∀ x y : D, SameCycle (σ * π * σ⁻¹) (σ x) (σ y) ↔ SameCycle π x y := by
    intro x y
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [hpow z] at hz
      have h1 : σ ((π ^ z) x) = σ y := by simpa [Equiv.Perm.mul_apply] using hz
      exact σ.injective h1
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      rw [hpow z]; simp [Equiv.Perm.mul_apply]
  refine Fintype.card_congr
    { toFun := Quotient.lift (fun x => Quotient.mk (cycleSetoid π) (σ⁻¹ x)) (fun x y hxy => by
        apply Quotient.sound
        have hinv : ∀ u : D, σ (σ⁻¹ u) = u := fun u => by
          change (σ * σ⁻¹) u = u; rw [mul_inv_cancel]; rfl
        have h' : SameCycle (σ * π * σ⁻¹) (σ (σ⁻¹ x)) (σ (σ⁻¹ y)) := by
          rw [hinv, hinv]; exact hxy
        exact (hiff _ _).mp h')
      invFun := Quotient.lift (fun x => Quotient.mk (cycleSetoid (σ * π * σ⁻¹)) (σ x)) (fun x y hxy => by
        apply Quotient.sound
        exact (hiff x y).mpr hxy)
      left_inv := fun q => Quotient.inductionOn q fun x => by simp
      right_inv := fun q => Quotient.inductionOn q fun x => by simp }

/-- **Transposition Cycle-Split Theorem (Case 1 — Same Cycle)**:
    If `a ≠ b` lie in the SAME cycle of `π`, then `π * swap a b` splits that cycle into TWO
    cycles, so `numCycles (π * Equiv.swap a b) = numCycles π + 1`. -/
theorem numCycles_mul_swap_same (π : Equiv.Perm D) {a b : D} (hab : a ≠ b)
    (hsame : SameCycle π a b) :
    numCycles (π * Equiv.swap a b) = numCycles π + 1 := by
  classical
  let π' : Equiv.Perm D := π * Equiv.swap a b
  have hπ'_a : π' a = π b := by simp [π', Equiv.Perm.mul_apply]
  have hπ'_b : π' b = π a := by simp [π', Equiv.Perm.mul_apply]
  have hπ'_other : ∀ x, x ≠ a → x ≠ b → π' x = π x := fun x hxa hxb => by
    simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hex_ba : ∃ k : ℕ, 1 ≤ k ∧ (π ^ k) b = a :=
    (sameCycle_iff_exists_nat_pos π b a).mp (sameCycle_symm hsame)
  let m : ℕ := Nat.find hex_ba
  have hm_spec : 1 ≤ m ∧ (π ^ m) b = a := Nat.find_spec hex_ba
  have hm_min : ∀ k < m, ¬ (1 ≤ k ∧ (π ^ k) b = a) := fun k hk => Nat.find_min hex_ba hk
  -- First arc `Aset = {π^k b | 1 ≤ k ≤ m}` containing `a` (`k = m`) and NOT `b`!
  let Aset : Set D := {x | ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (π ^ k) b = x}
  have ha_mem : a ∈ Aset := ⟨m, hm_spec.1, le_rfl, hm_spec.2⟩
  have hb_not_mem : b ∉ Aset := by
    rintro ⟨k, hk1, hkm, hkb⟩
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact hab (hm_spec.2.symm.trans hkb)
    · have hsub : (π ^ (m - k)) b = a := by
        have h1 : (π ^ (m - k)) ((π ^ k) b) = (π ^ m) b := by
          change ((π ^ (m - k)) * (π ^ k)) b = (π ^ m) b
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
        rw [hkb] at h1
        exact h1.trans hm_spec.2
      exact hm_min (m - k) (by omega) ⟨by omega, hsub⟩
  -- `π'` maps `Aset` into `Aset`!
  have hπ'_Aset : ∀ x ∈ Aset, π' x ∈ Aset := by
    rintro x ⟨k, hk1, hkm, rfl⟩
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rw [hm_spec.2, hπ'_a]
      exact ⟨1, le_rfl, hm_spec.1, by simp⟩
    · have hne_a : (π ^ k) b ≠ a := fun h => hm_min k hlt ⟨hk1, h⟩
      have hne_b : (π ^ k) b ≠ b := fun h => hb_not_mem ⟨k, hk1, hkm, h⟩
      rw [hπ'_other _ hne_a hne_b]
      refine ⟨k + 1, by omega, by omega, ?_⟩
      rw [pow_succ']; rfl
  -- Because `D` is finite and `π'` is injective, `π'` maps `Aset` BIJECTIVELY onto `Aset`
  -- and therefore `π'^z` preserves `Aset` for EVERY `z : ℤ`!
  have hfin_bij : ∀ x : D, π' x ∈ Aset ↔ x ∈ Aset := by
    let F : Finset D := Finset.univ.filter (fun x => x ∈ Aset)
    have himg_sub : F.image π' ⊆ F := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ'_Aset x (Finset.mem_filter.mp hx).2⟩
    have himg_eq : F.image π' = F :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective F π'.injective])
    intro x
    constructor
    · intro h
      have hy : π' x ∈ F.image π' := himg_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp hy
      have hux : u = x := π'.injective hu_eq
      exact hux ▸ (Finset.mem_filter.mp hu).2
    · exact hπ'_Aset x
  have hpow_Aset : ∀ (z : ℤ) (x : D), (π' ^ z) x ∈ Aset ↔ x ∈ Aset := by
    intro z
    induction z using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [zpow_succ_apply, hfin_bij]
      exact ih x
    | pred n ih =>
      intro x
      rw [← hfin_bij, zpow_pred_apply]
      exact ih x
  -- Every `x ∈ Aset` is `SameCycle π' a x`!
  have hAset_eq_a : ∀ x ∈ Aset, SameCycle π' a x := by
    rintro x ⟨k, hk1, hkm, rfl⟩
    have hstep : ∀ j : ℕ, 1 ≤ j → j ≤ m → (π' ^ j) a = (π ^ j) b := by
      intro j
      induction j with
      | zero => intro hj; omega
      | succ r ihr =>
        intro _ hrm
        cases r with
        | zero => simpa using hπ'_a
        | succ u =>
          have hprev := ihr (by omega) (by omega)
          have hne_a : (π ^ (u + 1)) b ≠ a := fun h => hm_min (u + 1) (by omega) ⟨by omega, h⟩
          have hne_b : (π ^ (u + 1)) b ≠ b := fun h => hb_not_mem ⟨u + 1, by omega, by omega, h⟩
          calc (π' ^ (u + 2)) a = π' ((π' ^ (u + 1)) a) := pow_succ_apply π' (u + 1) a
            _ = π' ((π ^ (u + 1)) b) := by rw [hprev]
            _ = π ((π ^ (u + 1)) b) := hπ'_other _ hne_a hne_b
            _ = (π ^ (u + 2)) b := (pow_succ_apply π (u + 1) b).symm
    exact ⟨(k : ℤ), by rw [zpow_natCast]; exact hstep k hk1 hkm⟩
  -- Symmetrically, every `x` in `SameCycle π b x` with `x ∉ Aset` satisfies `SameCycle π' b x`!
  have hRest_eq_b : ∀ x : D, SameCycle π b x → x ∉ Aset → SameCycle π' b x := by
    intro x hbx hx_not
    have hex_ab : ∃ k : ℕ, 1 ≤ k ∧ (π ^ k) a = b :=
      (sameCycle_iff_exists_nat_pos π a b).mp hsame
    let m₂ : ℕ := Nat.find hex_ab
    have hm2_spec : 1 ≤ m₂ ∧ (π ^ m₂) a = b := Nat.find_spec hex_ab
    have hm2_min : ∀ k < m₂, ¬ (1 ≤ k ∧ (π ^ k) a = b) := fun k hk => Nat.find_min hex_ab hk
    have hax : SameCycle π a x := sameCycle_trans hsame hbx
    obtain ⟨r, hr1, rfl⟩ := (sameCycle_iff_exists_nat_pos π a x).mp hax
    -- Reduce `r` to the minimal `r₀ ≥ 1` with `(π ^ r₀) a = (π ^ r) a`:
    have hex_r : ∃ k : ℕ, 1 ≤ k ∧ (π ^ k) a = (π ^ r) a := ⟨r, hr1, rfl⟩
    let r₀ : ℕ := Nat.find hex_r
    have hr0_spec : 1 ≤ r₀ ∧ (π ^ r₀) a = (π ^ r) a := Nat.find_spec hex_r
    have hr0_min : ∀ k < r₀, ¬ (1 ≤ k ∧ (π ^ k) a = (π ^ r) a) := fun k hk => Nat.find_min hex_r hk
    rw [← hr0_spec.2] at hx_not ⊢
    -- Show `r₀ ≤ m₂` (if `r₀ > m₂`, then `(π ^ r₀) a = (π ^ (r₀ - m₂)) b`; if `r₀ - m₂ ≤ m` it's in `Aset`!):
    have hr0_le : r₀ ≤ m₂ := by
      by_contra hgt; push Not at hgt
      -- `r₀ > m₂`, look at `d = r₀ - m₂ ≥ 1`: `(π ^ r₀) a = (π ^ d) b`!
      have hd_eq : (π ^ r₀) a = (π ^ (r₀ - m₂)) b := by
        rw [← hm2_spec.2]
        change (π ^ r₀) a = ((π ^ (r₀ - m₂)) * (π ^ m₂)) a
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
      by_cases hdm : r₀ - m₂ ≤ m
      · exact hx_not ⟨r₀ - m₂, by omega, hdm, hd_eq.symm⟩
      · -- `r₀ - m₂ > m`, so `(π ^ r₀) a = (π ^ (r₀ - m₂ - m)) a` with `1 ≤ r₀ - m₂ - m < r₀`, contradicting `hr0_min`!
        have hwrap : (π ^ (r₀ - m₂ - m)) a = (π ^ r₀) a := by
          rw [hd_eq, ← hm_spec.2]
          change ((π ^ (r₀ - m₂ - m)) * (π ^ m)) b = (π ^ (r₀ - m₂)) b
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        exact hr0_min (r₀ - m₂ - m) (by omega) ⟨by omega, hwrap.trans hr0_spec.2⟩
    -- Now step along `π'` from `b` for `r₀` steps (`1 ≤ r₀ ≤ m₂`)!
    have hstep2 : ∀ j : ℕ, 1 ≤ j → j ≤ m₂ → (π' ^ j) b = (π ^ j) a := by
      intro j
      induction j with
      | zero => intro hj; omega
      | succ u ihu =>
        intro _ hum
        cases u with
        | zero => simpa using hπ'_b
        | succ w =>
          have hprev := ihu (by omega) (by omega)
          have hne_b : (π ^ (w + 1)) a ≠ b := fun h => hm2_min (w + 1) (by omega) ⟨by omega, h⟩
          have hne_a : (π ^ (w + 1)) a ≠ a := fun h => by
            -- If `(π ^ (w+1)) a = a` with `1 ≤ w + 1 < m₂`, then `(π ^ (m₂ - (w+1))) a = b`, contradicting `hm2_min`!
            have h1 : (π ^ (m₂ - (w + 1))) a = b := by
              have h2 : (π ^ (m₂ - (w + 1))) ((π ^ (w + 1)) a) = (π ^ m₂) a := by
                change ((π ^ (m₂ - (w + 1))) * (π ^ (w + 1))) a = (π ^ m₂) a
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [h] at h2; exact h2.trans hm2_spec.2
            exact hm2_min (m₂ - (w + 1)) (by omega) ⟨by omega, h1⟩
          calc (π' ^ (w + 2)) b = π' ((π' ^ (w + 1)) b) := pow_succ_apply π' (w + 1) b
            _ = π' ((π ^ (w + 1)) a) := by rw [hprev]
            _ = π ((π ^ (w + 1)) a) := hπ'_other _ hne_a hne_b
            _ = (π ^ (w + 2)) a := (pow_succ_apply π (w + 1) a).symm
    exact ⟨(r₀ : ℤ), by rw [zpow_natCast]; exact hstep2 r₀ hr0_spec.1 hr0_le⟩
  -- For any `x` OUTSIDE the `π`-cycle of `a`, `π'` equals `π` along its entire cycle!
  have hOutside : ∀ x : D, ¬ SameCycle π a x → ∀ y : D, SameCycle π' x y ↔ SameCycle π x y := by
    intro x hnot y
    have hpow_eq : ∀ z : ℤ, (π' ^ z) x = (π ^ z) x := by
      intro z
      induction z using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        have hne_a : (π ^ (n : ℤ)) x ≠ a := fun h => hnot (sameCycle_symm ⟨(n : ℤ), h⟩)
        have hne_b : (π ^ (n : ℤ)) x ≠ b := fun h => hnot (sameCycle_trans hsame (sameCycle_symm ⟨(n : ℤ), h⟩))
        calc (π' ^ ((n : ℤ) + 1)) x = π' ((π' ^ (n : ℤ)) x) := zpow_succ_apply π' (n : ℤ) x
          _ = π' ((π ^ (n : ℤ)) x) := by rw [ih]
          _ = π ((π ^ (n : ℤ)) x) := hπ'_other _ hne_a hne_b
          _ = (π ^ ((n : ℤ) + 1)) x := (zpow_succ_apply π (n : ℤ) x).symm
      | pred n ih =>
        have hne_a : (π ^ (-(n : ℤ) - 1)) x ≠ a := fun h => hnot (sameCycle_symm ⟨-(n : ℤ) - 1, h⟩)
        have hne_b : (π ^ (-(n : ℤ) - 1)) x ≠ b := fun h => hnot (sameCycle_trans hsame (sameCycle_symm ⟨-(n : ℤ) - 1, h⟩))
        apply π'.injective
        rw [zpow_pred_apply, ih, hπ'_other _ hne_a hne_b, zpow_pred_apply]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, (hpow_eq z).symm.trans hz⟩, fun ⟨z, hz⟩ => ⟨z, (hpow_eq z).trans hz⟩⟩
  -- Every `π'`-cycle refines a `π`-cycle!
  have hrefine : ∀ x y : D, SameCycle π' x y → SameCycle π x y := by
    intro x y hxy
    by_cases hax : SameCycle π a x
    · by_cases hay : SameCycle π a y
      · exact sameCycle_trans (sameCycle_symm hax) hay
      · exfalso
        have h1 := (hOutside y hay x).mp (sameCycle_symm hxy)
        exact hay (sameCycle_trans hax (sameCycle_symm h1))
    · exact (hOutside x hax y).mp hxy
  -- Build explicit bijection `Quotient (cycleSetoid π') ≃ Option (Quotient (cycleSetoid π))`!
  -- Send `⟦x⟧_{π'}` to `none` iff `x ∈ Aset`, else `some ⟦x⟧_π`!
  have hnot_ab' : ¬ SameCycle π' a b := fun ⟨z, hz⟩ => hb_not_mem (hz ▸ (hpow_Aset z a).mpr ha_mem)
  have hAset_in_orbit : ∀ x ∈ Aset, SameCycle π a x := by
    rintro x ⟨k, _, _, rfl⟩
    exact sameCycle_trans hsame ⟨(k : ℤ), by rw [zpow_natCast]⟩
  let toOpt : Quotient (cycleSetoid π') → Option (Quotient (cycleSetoid π)) :=
    Quotient.lift (fun x => if x ∈ Aset then none else some (Quotient.mk (cycleSetoid π) x))
      (fun x y hxy => by
        have hiff : x ∈ Aset ↔ y ∈ Aset := by
          obtain ⟨z, rfl⟩ := hxy
          exact (hpow_Aset z x).symm
        by_cases hx : x ∈ Aset
        · have hy : y ∈ Aset := hiff.mp hx
          simp [hx, hy]
        · have hy : y ∉ Aset := fun h => hx (hiff.mpr h)
          simp only [hx, hy, ↓reduceIte]
          exact congrArg some (Quotient.sound (hrefine x y hxy)))
  let fromOpt : Option (Quotient (cycleSetoid π)) → Quotient (cycleSetoid π')
    | none => Quotient.mk (cycleSetoid π') a
    | some q =>
      Quotient.liftOn q (fun x => if SameCycle π a x then Quotient.mk (cycleSetoid π') b
                                  else Quotient.mk (cycleSetoid π') x)
        (fun x y hxy => by
          have hiff : SameCycle π a x ↔ SameCycle π a y :=
            ⟨fun h => sameCycle_trans h hxy, fun h => sameCycle_trans h (sameCycle_symm hxy)⟩
          by_cases hax : SameCycle π a x
          · have hay : SameCycle π a y := hiff.mp hax
            simp [hax, hay]
          · have hay : ¬ SameCycle π a y := fun h => hax (hiff.mpr h)
            simp [hax, hay]
            exact Quotient.sound ((hOutside x hax y).mpr hxy))
  have hbij : Quotient (cycleSetoid π') ≃ Option (Quotient (cycleSetoid π)) :=
    { toFun := toOpt
      invFun := fromOpt
      left_inv := fun q => Quotient.inductionOn q fun x => by
        dsimp only [toOpt, Quotient.lift_mk]
        by_cases hx : x ∈ Aset
        · simp only [hx, ↓reduceIte, fromOpt]
          exact Quotient.sound (hAset_eq_a x hx)
        · simp only [hx, ↓reduceIte, fromOpt, Quotient.liftOn_mk]
          by_cases hax : SameCycle π a x
          · simp only [hax, ↓reduceIte]
            exact Quotient.sound (hRest_eq_b x (sameCycle_trans (sameCycle_symm hsame) hax) hx)
          · simp [hax]
      right_inv := fun o => by
        cases o with
        | none => simp [fromOpt, toOpt, ha_mem]
        | some q =>
          refine Quotient.inductionOn q fun x => ?_
          dsimp only [fromOpt, Quotient.liftOn_mk]
          by_cases hax : SameCycle π a x
          · simp only [hax, ↓reduceIte, toOpt, Quotient.lift_mk, hb_not_mem]
            exact congrArg some (Quotient.sound (sameCycle_trans (sameCycle_symm hsame) hax))
          · have hx_not : x ∉ Aset := fun hx => hax (hAset_in_orbit x hx)
            simp [hax, toOpt, hx_not] }
  unfold numCycles
  rw [Fintype.card_congr hbij, Fintype.card_option]

/-- **Transposition Cycle-Merge Theorem (Case 2 — Different Cycles)**:
    If `a` and `b` lie in DIFFERENT cycles of `π`, then `π * swap a b` merges those two cycles
    into ONE, so `numCycles (π * Equiv.swap a b) + 1 = numCycles π`. -/
theorem numCycles_mul_swap_diff (π : Equiv.Perm D) {a b : D}
    (hdiff : ¬ SameCycle π a b) :
    numCycles (π * Equiv.swap a b) + 1 = numCycles π := by
  have hab : a ≠ b := fun h => hdiff (h ▸ sameCycle_refl π a)
  let π' : Equiv.Perm D := π * Equiv.swap a b
  -- First show `SameCycle π' a b`: starting from `a`, `π' a = π b`, and iterating `π'` walks
  -- through the entire `π`-cycle of `b` (never hitting `a`!) until returning to `b`!
  have hsame' : SameCycle π' a b := by
    have hord : 0 < orderOf π := orderOf_pos π
    have hstep : ∀ k : ℕ, 1 ≤ k → (∀ j, 1 ≤ j → j < k → (π ^ j) b ≠ b) → (π' ^ k) a = (π ^ k) b := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ r ihr =>
        intro _ hno
        cases r with
        | zero => simp [π', Equiv.Perm.mul_apply]
        | succ u =>
          have hprev := ihr (by omega) (fun j hj1 hj2 => hno j hj1 (by omega))
          have hne_b : (π ^ (u + 1)) b ≠ b := hno (u + 1) (by omega) (by omega)
          have hne_a : (π ^ (u + 1)) b ≠ a := fun h =>
            hdiff (sameCycle_symm ⟨((u + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩)
          calc (π' ^ (u + 2)) a = π' ((π' ^ (u + 1)) a) := pow_succ_apply π' (u + 1) a
            _ = π' ((π ^ (u + 1)) b) := by rw [hprev]
            _ = π ((π ^ (u + 1)) b) := by simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
            _ = (π ^ (u + 2)) b := (pow_succ_apply π (u + 1) b).symm
    have hex_ret : ∃ k : ℕ, 1 ≤ k ∧ (π ^ k) b = b :=
      ⟨orderOf π, hord, by rw [pow_orderOf_eq_one]; rfl⟩
    let k₀ : ℕ := Nat.find hex_ret
    have hk0_spec : 1 ≤ k₀ ∧ (π ^ k₀) b = b := Nat.find_spec hex_ret
    have hk0_min : ∀ j < k₀, ¬ (1 ≤ j ∧ (π ^ j) b = b) := fun j hj => Nat.find_min hex_ret hj
    refine ⟨(k₀ : ℤ), ?_⟩
    rw [zpow_natCast, hstep k₀ hk0_spec.1 (fun j hj1 hj2 h => hk0_min j hj2 ⟨hj1, h⟩), hk0_spec.2]
  have hback : π' * Equiv.swap a b = π := by
    ext x; simp [π']
  have h1 := numCycles_mul_swap_same π' hab hsame'
  rw [hback] at h1
  exact h1.symm

end CycleSplit

/-! ## Section 2: Combinatorial Planar Maps & Exact Euler Polyhedral Formula (`V + F = E + 2`) -/

/-- A finite combinatorial map (ribbon graph / rotation system) on dart set `D`:
    - `α` is a fixed-point-free involution pairing opposite half-edges of each edge;
    - `σ` is the cyclic vertex-rotation permutation whose cycles are vertices;
    - `φ = σ * α` is the face-boundary permutation whose cycles are faces. -/
structure CombMap (D : Type*) [Fintype D] [DecidableEq D] where
  α : Equiv.Perm D
  σ : Equiv.Perm D
  α_inv : ∀ d, α (α d) = d
  α_no_fp : ∀ d, α d ≠ d

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Face permutation `φ = σ * α`. -/
def φ (M : CombMap D) : Equiv.Perm D := M.σ * M.α

/-- Number of vertices `V` (cycles of `σ`). -/
noncomputable def numV (M : CombMap D) : ℕ := numCycles M.σ

/-- Number of edges `E = |D| / 2` (cycles of the fixed-point-free involution `α`). -/
noncomputable def numE (M : CombMap D) : ℕ := numCycles M.α

/-- Number of faces `F` (cycles of `φ = σ * α`). -/
noncomputable def numF (M : CombMap D) : ℕ := numCycles M.φ

/-- Handshaking lemma for darts: `2 * numE M = Fintype.card D`. -/
theorem two_mul_numE (M : CombMap D) : 2 * M.numE = Fintype.card D := by
  classical
  -- Every `α`-cycle has size exactly 2: `{d, α d}` with `α d ≠ d`!
  have hpair : ∀ d : D, (Finset.univ.filter (fun x : D => SameCycle M.α d x)) = {d, M.α d} := by
    intro d
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hα2 : M.α ^ (2 : ℕ) = 1 := by
      ext y; simp [sq, Equiv.Perm.mul_apply, M.α_inv]
    constructor
    · rintro ⟨z, rfl⟩
      have hdiv : z = 2 * (z / 2) + z % 2 := by omega
      have h2z : M.α ^ (2 : ℤ) = 1 := by change M.α ^ ((2 : ℕ) : ℤ) = 1; rw [zpow_natCast]; exact hα2
      have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rw [hdiv, zpow_add, zpow_mul, h2z, one_zpow, one_mul]
      rcases hmod with h0 | h1
      · left; rw [h0, zpow_zero]; rfl
      · right; rw [h1, zpow_one]
    · rintro (hx | hx)
      · rw [hx]; exact sameCycle_refl M.α d
      · rw [hx]; exact ⟨1, by simp⟩
  have hcard_fiber : ∀ q : Quotient (cycleSetoid M.α),
      (Finset.univ.filter (fun x : D => Quotient.mk (cycleSetoid M.α) x = q)).card = 2 := by
    intro q
    refine Quotient.inductionOn q fun d => ?_
    have heq : Finset.univ.filter (fun x : D => Quotient.mk (cycleSetoid M.α) x = Quotient.mk (cycleSetoid M.α) d) =
        Finset.univ.filter (fun x : D => SameCycle M.α d x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
      exact ⟨fun h => sameCycle_symm h, fun h => sameCycle_symm h⟩
    rw [heq, hpair d, Finset.card_pair (M.α_no_fp d).symm]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun x : D => Quotient.mk (cycleSetoid M.α) x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp_rw [hcard_fiber] at hsum
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.card_univ] at hsum
  unfold numE numCycles
  omega

/-- Auxiliary sum-type lift of a permutation `π` on `D` extended by `τ` on `Fin 2`. -/
def sumPerm (π : Equiv.Perm D) (τ : Equiv.Perm (Fin 2)) : Equiv.Perm (D ⊕ Fin 2) :=
  Equiv.sumCongr π τ

omit [DecidableEq D] in
lemma numCycles_sumPerm (π : Equiv.Perm D) (τ : Equiv.Perm (Fin 2)) :
    numCycles (sumPerm π τ) = numCycles π + numCycles τ := by
  classical
  have hpow : ∀ (z : ℤ), (sumPerm π τ) ^ z = sumPerm (π ^ z) (τ ^ z) := by
    intro z
    induction z using Int.induction_on with
    | zero => ext x; cases x <;> rfl
    | succ n ih =>
      ext x
      rw [zpow_succ_apply, ih]
      cases x with
      | inl d => change Sum.inl (π ((π ^ (n : ℤ)) d)) = Sum.inl ((π ^ ((n : ℤ) + 1)) d); rw [zpow_succ_apply]
      | inr i => change Sum.inr (τ ((τ ^ (n : ℤ)) i)) = Sum.inr ((τ ^ ((n : ℤ) + 1)) i); rw [zpow_succ_apply]
    | pred n ih =>
      ext x
      apply (sumPerm π τ).injective
      rw [zpow_pred_apply, ih]
      cases x with
      | inl d => change Sum.inl ((π ^ (-(n : ℤ))) d) = Sum.inl (π ((π ^ (-(n : ℤ) - 1)) d)); rw [zpow_pred_apply]
      | inr i => change Sum.inr ((τ ^ (-(n : ℤ))) i) = Sum.inr (τ ((τ ^ (-(n : ℤ) - 1)) i)); rw [zpow_pred_apply]
  have hsame_ll : ∀ a b : D, SameCycle (sumPerm π τ) (Sum.inl a) (Sum.inl b) ↔ SameCycle π a b := by
    intro a b; constructor
    · rintro ⟨z, hz⟩; rw [hpow z] at hz; exact ⟨z, Sum.inl.inj hz⟩
    · rintro ⟨z, rfl⟩; exact ⟨z, by rw [hpow z]; rfl⟩
  have hsame_rr : ∀ a b : Fin 2, SameCycle (sumPerm π τ) (Sum.inr a) (Sum.inr b) ↔ SameCycle τ a b := by
    intro a b; constructor
    · rintro ⟨z, hz⟩; rw [hpow z] at hz; exact ⟨z, Sum.inr.inj hz⟩
    · rintro ⟨z, rfl⟩; exact ⟨z, by rw [hpow z]; rfl⟩
  have hsame_lr : ∀ (a : D) (b : Fin 2), ¬ SameCycle (sumPerm π τ) (Sum.inl a) (Sum.inr b) := by
    rintro a b ⟨z, hz⟩; rw [hpow z] at hz; exact Sum.inl_ne_inr hz
  have hbij : Quotient (cycleSetoid (sumPerm π τ)) ≃
      Quotient (cycleSetoid π) ⊕ Quotient (cycleSetoid τ) :=
    { toFun := Quotient.lift
        (fun x => match x with
          | Sum.inl d => Sum.inl (Quotient.mk (cycleSetoid π) d)
          | Sum.inr i => Sum.inr (Quotient.mk (cycleSetoid τ) i))
        (fun x y hxy => by
          cases x <;> cases y
          · exact congrArg Sum.inl (Quotient.sound ((hsame_ll _ _).mp hxy))
          · exact (hsame_lr _ _ hxy).elim
          · exact (hsame_lr _ _ (sameCycle_symm hxy)).elim
          · exact congrArg Sum.inr (Quotient.sound ((hsame_rr _ _).mp hxy)))
      invFun := fun s => match s with
        | Sum.inl q => Quotient.liftOn q (fun d => Quotient.mk (cycleSetoid (sumPerm π τ)) (Sum.inl d))
            (fun a b h => Quotient.sound ((hsame_ll a b).mpr h))
        | Sum.inr q => Quotient.liftOn q (fun i => Quotient.mk (cycleSetoid (sumPerm π τ)) (Sum.inr i))
            (fun a b h => Quotient.sound ((hsame_rr a b).mpr h))
      left_inv := fun q => Quotient.inductionOn q fun x => by cases x <;> rfl
      right_inv := fun s => by
        cases s with
        | inl q => refine Quotient.inductionOn q fun d => rfl
        | inr q => refine Quotient.inductionOn q fun i => rfl }
  unfold numCycles
  rw [Fintype.card_congr hbij, Fintype.card_sum]

/-- Disjoint union of `M` with a single isolated edge `{inr 0, inr 1}`. -/
def addIsolatedEdge (M : CombMap D) : CombMap (D ⊕ Fin 2) where
  α := sumPerm M.α (Equiv.swap (0 : Fin 2) 1)
  σ := sumPerm M.σ 1
  α_inv := fun x => by
    cases x with
    | inl d => simp [sumPerm, M.α_inv]
    | inr i => fin_cases i <;> rfl
  α_no_fp := fun x => by
    cases x with
    | inl d => intro h; exact M.α_no_fp d (Sum.inl.inj h)
    | inr i => fin_cases i <;> intro h <;> cases Sum.inr.inj h

/-- **Operation 1 (Leaf Attachment)** at dart `u ∈ D`: attaches a new pendant edge + leaf vertex. -/
def attachLeaf (M : CombMap D) (u : D) : CombMap (D ⊕ Fin 2) where
  α := (M.addIsolatedEdge).α
  σ := (M.addIsolatedEdge).σ * Equiv.swap (Sum.inl u) (Sum.inr 0)
  α_inv := (M.addIsolatedEdge).α_inv
  α_no_fp := (M.addIsolatedEdge).α_no_fp

/-- **Operation 2 (Same-Face Chord Addition)** at corners `u, v ∈ D` lying on the same face
    (`SameCycle M.φ (M.α u) (M.α v)`): splits that face into TWO faces! -/
def addFaceChord (M : CombMap D) (u v : D) : CombMap (D ⊕ Fin 2) where
  α := (M.addIsolatedEdge).α
  σ := (M.attachLeaf u).σ * Equiv.swap (Sum.inl v) (Sum.inr 1)
  α_inv := (M.addIsolatedEdge).α_inv
  α_no_fp := (M.addIsolatedEdge).α_no_fp

private lemma numCycles_id_fin2 : numCycles (1 : Equiv.Perm (Fin 2)) = 2 := by
  classical
  have hbij : Quotient (cycleSetoid (1 : Equiv.Perm (Fin 2))) ≃ Fin 2 :=
    { toFun := Quotient.lift id (fun a b ⟨z, hz⟩ => by simpa using hz)
      invFun := Quotient.mk (cycleSetoid 1)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }
  unfold numCycles
  rw [Fintype.card_congr hbij, Fintype.card_fin]

private lemma numCycles_swap_fin2 : numCycles (Equiv.swap (0 : Fin 2) 1) = 1 := by
  classical
  have hbij : Quotient (cycleSetoid (Equiv.swap (0 : Fin 2) 1)) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => Quotient.mk (cycleSetoid (Equiv.swap (0 : Fin 2) 1)) 0
      left_inv := fun q => Quotient.inductionOn q fun i => by
        apply Quotient.sound
        fin_cases i
        · exact sameCycle_refl _ 0
        · exact ⟨1, by decide⟩
      right_inv := fun () => rfl }
  unfold numCycles
  rw [Fintype.card_congr hbij, Fintype.card_unit]

/-- Exact Euler deltas for **Leaf Attachment**: `ΔV = +1, ΔE = +1, ΔF = 0`! -/
theorem attachLeaf_deltas (M : CombMap D) (u : D) :
    (M.attachLeaf u).numV = M.numV + 1 ∧
    (M.attachLeaf u).numE = M.numE + 1 ∧
    (M.attachLeaf u).numF = M.numF := by
  have hE : (M.attachLeaf u).numE = M.numE + 1 := by
    unfold numE attachLeaf addIsolatedEdge
    rw [numCycles_sumPerm, numCycles_swap_fin2]
  have hV_iso : (M.addIsolatedEdge).numV = M.numV + 2 := by
    unfold numV addIsolatedEdge
    rw [numCycles_sumPerm, numCycles_id_fin2]
  have hF_iso : (M.addIsolatedEdge).numF = M.numF + 1 := by
    unfold numF φ addIsolatedEdge
    have hmul : sumPerm M.σ 1 * sumPerm M.α (Equiv.swap (0 : Fin 2) 1) =
        sumPerm (M.σ * M.α) (Equiv.swap (0 : Fin 2) 1) := by
      ext x; cases x <;> rfl
    rw [hmul, numCycles_sumPerm, numCycles_swap_fin2]
  have hdiff_σ : ¬ SameCycle (M.addIsolatedEdge).σ (Sum.inl u) (Sum.inr 0) := by
    rintro ⟨z, hz⟩
    have hpow : ∀ n : ℤ, ((M.addIsolatedEdge).σ ^ n) (Sum.inl u) = Sum.inl ((M.σ ^ n) u) := by
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih =>
        rw [zpow_succ_apply, ih]; change Sum.inl (M.σ ((M.σ ^ (k : ℤ)) u)) = Sum.inl ((M.σ ^ ((k : ℤ) + 1)) u)
        rw [zpow_succ_apply]
      | pred k ih =>
        apply (M.addIsolatedEdge).σ.injective
        rw [zpow_pred_apply, ih]
        change Sum.inl ((M.σ ^ (-(k : ℤ))) u) = Sum.inl (M.σ ((M.σ ^ (-(k : ℤ) - 1)) u))
        rw [zpow_pred_apply]
    rw [hpow z] at hz
    exact Sum.inl_ne_inr hz
  have hV : (M.attachLeaf u).numV = M.numV + 1 := by
    have h1 := numCycles_mul_swap_diff (M.addIsolatedEdge).σ hdiff_σ
    change (M.attachLeaf u).numV + 1 = (M.addIsolatedEdge).numV at h1
    omega
  -- For `φ`: `(σ₀ * swap (inl u) (inr 0)) * α₀ = (σ₀ * α₀) * swap (α₀ (inl u)) (α₀ (inr 0)) = φ₀ * swap (inl (α u)) (inr 1)`!
  have hφ_eq : (M.attachLeaf u).φ =
      (M.addIsolatedEdge).φ * Equiv.swap (Sum.inl (M.α u)) (Sum.inr 1) := by
    ext x
    simp only [φ, attachLeaf, Equiv.Perm.mul_apply]
    have hswap : ∀ y : D ⊕ Fin 2,
        Equiv.swap (Sum.inl u) (Sum.inr 0) ((M.addIsolatedEdge).α y) =
        (M.addIsolatedEdge).α (Equiv.swap (Sum.inl (M.α u)) (Sum.inr 1) y) := by
      intro y
      have hα_l : (M.addIsolatedEdge).α (Sum.inl (M.α u)) = Sum.inl u := by
        simp [addIsolatedEdge, sumPerm, M.α_inv]
      have hα_r : (M.addIsolatedEdge).α (Sum.inr 1) = Sum.inr 0 := by
        simp [addIsolatedEdge, sumPerm]
      by_cases h1 : y = Sum.inl (M.α u)
      · subst h1; simp [hα_l, hα_r]
      · by_cases h2 : y = Sum.inr 1
        · subst h2; simp [hα_l, hα_r]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have h1' : (M.addIsolatedEdge).α y ≠ Sum.inl u := fun h => h1 ((M.addIsolatedEdge).α.injective (h.trans hα_l.symm))
          have h2' : (M.addIsolatedEdge).α y ≠ Sum.inr 0 := fun h => h2 ((M.addIsolatedEdge).α.injective (h.trans hα_r.symm))
          rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
    rw [hswap x]
  have hdiff_φ : ¬ SameCycle (M.addIsolatedEdge).φ (Sum.inl (M.α u)) (Sum.inr 1) := by
    rintro ⟨z, hz⟩
    have hmul : (M.addIsolatedEdge).φ = sumPerm (M.σ * M.α) (Equiv.swap (0 : Fin 2) 1) := by
      ext x; cases x <;> rfl
    have hpow : ∀ n : ℤ, ((M.addIsolatedEdge).φ ^ n) (Sum.inl (M.α u)) = Sum.inl (((M.σ * M.α) ^ n) (M.α u)) := by
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih =>
        rw [zpow_succ_apply, ih, hmul]
        change Sum.inl ((M.σ * M.α) (((M.σ * M.α) ^ (k : ℤ)) (M.α u))) = Sum.inl (((M.σ * M.α) ^ ((k : ℤ) + 1)) (M.α u))
        rw [zpow_succ_apply]
      | pred k ih =>
        apply (M.addIsolatedEdge).φ.injective
        rw [zpow_pred_apply, ih, hmul]
        change Sum.inl (((M.σ * M.α) ^ (-(k : ℤ))) (M.α u)) = Sum.inl ((M.σ * M.α) (((M.σ * M.α) ^ (-(k : ℤ) - 1)) (M.α u)))
        rw [zpow_pred_apply]
    rw [hpow z] at hz
    exact Sum.inl_ne_inr hz
  have hF : (M.attachLeaf u).numF = M.numF := by
    have h1 := numCycles_mul_swap_diff (M.addIsolatedEdge).φ hdiff_φ
    rw [← hφ_eq] at h1
    change (M.attachLeaf u).numF + 1 = (M.addIsolatedEdge).numF at h1
    omega
  exact ⟨hV, hE, hF⟩

/-- Exact Euler deltas for **Same-Face Chord Addition** (`SameCycle M.φ (M.α u) (M.α v)`):
    `ΔV = 0, ΔE = +1, ΔF = +1`! -/
theorem addFaceChord_deltas (M : CombMap D) (u v : D)
    (hsame : SameCycle M.φ (M.α u) (M.α v)) :
    (M.addFaceChord u v).numV = M.numV ∧
    (M.addFaceChord u v).numE = M.numE + 1 ∧
    (M.addFaceChord u v).numF = M.numF + 1 := by
  obtain ⟨hV1, hE1, hF1⟩ := M.attachLeaf_deltas u
  have hE : (M.addFaceChord u v).numE = M.numE + 1 := hE1
  -- In `M.attachLeaf u`, `inr 1` is a FIXED POINT of `σ₁`, so it is NOT in the same `σ₁`-cycle as `inl v`!
  have hfix_r1 : (M.attachLeaf u).σ (Sum.inr 1) = Sum.inr 1 := by
    simp [attachLeaf, addIsolatedEdge, sumPerm, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (show (Sum.inr 1 : D ⊕ Fin 2) ≠ Sum.inl u by simp)
        (fun h => by cases Sum.inr.inj h : (Sum.inr 1 : D ⊕ Fin 2) ≠ Sum.inr 0)]
  have hdiff_σ : ¬ SameCycle (M.attachLeaf u).σ (Sum.inl v) (Sum.inr 1) := by
    intro h
    obtain ⟨z, hz⟩ := sameCycle_symm h
    have hpow : ∀ n : ℤ, ((M.attachLeaf u).σ ^ n) (Sum.inr 1) = Sum.inr 1 := by
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [zpow_succ_apply, ih, hfix_r1]
      | pred k ih => apply (M.attachLeaf u).σ.injective; rw [zpow_pred_apply, ih, hfix_r1]
    rw [hpow z] at hz
    exact Sum.inr_ne_inl hz
  have hV : (M.addFaceChord u v).numV = M.numV := by
    have h1 := numCycles_mul_swap_diff (M.attachLeaf u).σ hdiff_σ
    change (M.addFaceChord u v).numV + 1 = (M.attachLeaf u).numV at h1
    omega
  -- For `φ`: `(σ₁ * swap (inl v) (inr 1)) * α₀ = φ₁ * swap (inl (α v)) (inr 0)`!
  have hφ_eq : (M.addFaceChord u v).φ =
      (M.attachLeaf u).φ * Equiv.swap (Sum.inl (M.α v)) (Sum.inr 0) := by
    ext x
    simp only [φ, addFaceChord, Equiv.Perm.mul_apply]
    have hswap : ∀ y : D ⊕ Fin 2,
        Equiv.swap (Sum.inl v) (Sum.inr 1) ((M.addIsolatedEdge).α y) =
        (M.addIsolatedEdge).α (Equiv.swap (Sum.inl (M.α v)) (Sum.inr 0) y) := by
      intro y
      have hα_l : (M.addIsolatedEdge).α (Sum.inl (M.α v)) = Sum.inl v := by
        simp [addIsolatedEdge, sumPerm, M.α_inv]
      have hα_r : (M.addIsolatedEdge).α (Sum.inr 0) = Sum.inr 1 := by
        simp [addIsolatedEdge, sumPerm]
      by_cases h1 : y = Sum.inl (M.α v)
      · subst h1; simp [hα_l, hα_r]
      · by_cases h2 : y = Sum.inr 0
        · subst h2; simp [hα_l, hα_r]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have h1' : (M.addIsolatedEdge).α y ≠ Sum.inl v := fun h => h1 ((M.addIsolatedEdge).α.injective (h.trans hα_l.symm))
          have h2' : (M.addIsolatedEdge).α y ≠ Sum.inr 1 := fun h => h2 ((M.addIsolatedEdge).α.injective (h.trans hα_r.symm))
          rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
    rw [hswap x]; rfl
  -- Prove `SameCycle (M.attachLeaf u).φ (Sum.inl (M.α v)) (Sum.inr 0)`!
  -- Because `φ₁ = φ₀ * swap (inl (α u)) (inr 1)` merged the `φ₀`-cycle of `inl (α u)` with `{inr 0, inr 1}`!
  have hsame_φ : SameCycle (M.attachLeaf u).φ (Sum.inl (M.α v)) (Sum.inr 0) := by
    have hφ1_lu : (M.attachLeaf u).φ (Sum.inl (M.α u)) = Sum.inr 0 := by
      simp [φ, attachLeaf, addIsolatedEdge, sumPerm, Equiv.Perm.mul_apply, M.α_inv]
    have hφ1_other : ∀ x : D, x ≠ M.α u → (M.attachLeaf u).φ (Sum.inl x) = Sum.inl (M.φ x) := fun x hxu => by
      have hne : M.α x ≠ u := fun h => hxu (by rw [← M.α_inv x, h])
      simp [φ, attachLeaf, addIsolatedEdge, sumPerm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (show (Sum.inl (M.α x) : D ⊕ Fin 2) ≠ Sum.inl u by simp [hne])
          (show (Sum.inl (M.α x) : D ⊕ Fin 2) ≠ Sum.inr 0 by simp)]
    -- Step from `Sum.inl (M.α v)` to `Sum.inl (M.α u)` along `M.φ` in minimal steps `k₀ ≥ 0`, never hitting `α u` earlier!
    obtain ⟨k, _, hk⟩ := (sameCycle_iff_exists_nat_pos M.φ (M.α v) (M.α u)).mp (sameCycle_symm hsame)
    have hex0 : ∃ j : ℕ, (M.φ ^ j) (M.α v) = M.α u := ⟨k, hk⟩
    let j₀ : ℕ := Nat.find hex0
    have hj0_eq : (M.φ ^ j₀) (M.α v) = M.α u := Nat.find_spec hex0
    have hj0_min : ∀ i < j₀, (M.φ ^ i) (M.α v) ≠ M.α u := fun i hi => Nat.find_min hex0 hi
    have hstep : ∀ i ≤ j₀, ((M.attachLeaf u).φ ^ i) (Sum.inl (M.α v)) = Sum.inl ((M.φ ^ i) (M.α v)) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ r ihr =>
        intro hr
        have hprev := ihr (by omega)
        calc ((M.attachLeaf u).φ ^ (r + 1)) (Sum.inl (M.α v))
            = (M.attachLeaf u).φ (((M.attachLeaf u).φ ^ r) (Sum.inl (M.α v))) := by rw [pow_succ']; rfl
          _ = (M.attachLeaf u).φ (Sum.inl ((M.φ ^ r) (M.α v))) := by rw [hprev]
          _ = Sum.inl (M.φ ((M.φ ^ r) (M.α v))) := hφ1_other _ (hj0_min r (by omega))
          _ = Sum.inl ((M.φ ^ (r + 1)) (M.α v)) := by rw [pow_succ']; rfl
    have hreach_u : SameCycle (M.attachLeaf u).φ (Sum.inl (M.α v)) (Sum.inl (M.α u)) :=
      ⟨(j₀ : ℤ), by rw [zpow_natCast, hstep j₀ le_rfl, hj0_eq]⟩
    exact sameCycle_trans hreach_u ⟨1, by simpa using hφ1_lu⟩
  have hF : (M.addFaceChord u v).numF = M.numF + 1 := by
    have hne : (Sum.inl (M.α v) : D ⊕ Fin 2) ≠ Sum.inr 0 := Sum.inl_ne_inr
    have h1 := numCycles_mul_swap_same (M.attachLeaf u).φ hne hsame_φ
    rw [← hφ_eq] at h1
    change (M.addFaceChord u v).numF = (M.attachLeaf u).numF + 1 at h1
    omega
  exact ⟨hV, hE, hF⟩

/-- Base single-edge planar combinatorial map (`V = 2, E = 1, F = 1`, `V + F = E + 2`). -/
def singleEdgeMap : CombMap (Fin 2) where
  α := Equiv.swap 0 1
  σ := 1
  α_inv := fun i => by fin_cases i <;> rfl
  α_no_fp := fun i => by fin_cases i <;> decide

theorem singleEdgeMap_euler :
    singleEdgeMap.numV = 2 ∧ singleEdgeMap.numE = 1 ∧ singleEdgeMap.numF = 1 := by
  refine ⟨numCycles_id_fin2, numCycles_swap_fin2, ?_⟩
  unfold numF φ singleEdgeMap
  simpa using numCycles_swap_fin2

/-- Inductive genus-0 (connected planar) combinatorial map relation:
    generated from a single edge by leaf attachments and same-face chord additions. -/
inductive IsPlanarMap : ∀ (D : Type) [Fintype D] [DecidableEq D], CombMap D → Prop
  | singleEdge : IsPlanarMap (Fin 2) singleEdgeMap
  | attachLeaf {D : Type} [Fintype D] [DecidableEq D] {M : CombMap D}
      (hM : IsPlanarMap D M) (u : D) : IsPlanarMap (D ⊕ Fin 2) (M.attachLeaf u)
  | addFaceChord {D : Type} [Fintype D] [DecidableEq D] {M : CombMap D}
      (hM : IsPlanarMap D M) (u v : D) (hsame : SameCycle M.φ (M.α u) (M.α v)) :
      IsPlanarMap (D ⊕ Fin 2) (M.addFaceChord u v)

/-- **Euler's Polyhedral Formula (1752) on Combinatorial Planar Maps (100% from scratch)**:
    Every connected planar combinatorial map satisfies `V + F = E + 2`. -/
theorem euler_formula_planarMap {D : Type} [Fintype D] [DecidableEq D] {M : CombMap D}
    (hM : IsPlanarMap D M) :
    M.numV + M.numF = M.numE + 2 := by
  induction hM with
  | singleEdge =>
    obtain ⟨hV, hE, hF⟩ := singleEdgeMap_euler
    omega
  | @attachLeaf E _ _ N _ u ih =>
    obtain ⟨hV, hE, hF⟩ := attachLeaf_deltas N u
    omega
  | @addFaceChord E _ _ N _ u v hsame ih =>
    obtain ⟨hV, hE, hF⟩ := addFaceChord_deltas N u v hsame
    omega

/-- Face degree (length of the `φ`-cycle containing dart `d`). -/
noncomputable def faceDeg (M : CombMap D) (d : D) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : D => SameCycle M.φ d x)).card

/-- Face-degree handshaking bound: if every face cycle has length `≥ g`, then `g * F ≤ 2 * E`. -/
theorem face_girth_bound (M : CombMap D) (g : ℕ)
    (hg : ∀ d : D, g ≤ M.faceDeg d) :
    g * M.numF ≤ 2 * M.numE := by
  classical
  have hcard_fiber : ∀ q : Quotient (cycleSetoid M.φ),
      g ≤ (Finset.univ.filter (fun x : D => Quotient.mk (cycleSetoid M.φ) x = q)).card := by
    intro q
    refine Quotient.inductionOn q fun d => ?_
    have heq : Finset.univ.filter (fun x : D => Quotient.mk (cycleSetoid M.φ) x = Quotient.mk (cycleSetoid M.φ) d) =
        Finset.univ.filter (fun x : D => SameCycle M.φ d x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
      exact ⟨fun h => sameCycle_symm h, fun h => sameCycle_symm h⟩
    rw [heq]; exact hg d
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun x : D => Quotient.mk (cycleSetoid M.φ) x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have hle : ∑ _q : Quotient (cycleSetoid M.φ), g ≤
      ∑ q : Quotient (cycleSetoid M.φ), (Finset.univ.filter (fun x : D => Quotient.mk (cycleSetoid M.φ) x = q)).card :=
    Finset.sum_le_sum fun q _ => hcard_fiber q
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm] at hle
  rw [Finset.card_univ] at hsum
  have h2E := M.two_mul_numE
  unfold numF numCycles
  omega

/-- **Planar Edge Bound (`E ≤ 3V - 6`)**:
    Every planar map with every face of degree `≥ 3` satisfies `E + 6 ≤ 3 * V`. -/
theorem planar_edge_bound {D : Type} [Fintype D] [DecidableEq D] {M : CombMap D}
    (hM : IsPlanarMap D M) (h3 : ∀ d : D, 3 ≤ M.faceDeg d) :
    M.numE + 6 ≤ 3 * M.numV := by
  have heul := euler_formula_planarMap hM
  have hg := face_girth_bound M 3 h3
  omega

/-- **Triangle-Free Planar Edge Bound (`E ≤ 2V - 4`)**:
    Every planar map with every face of degree `≥ 4` satisfies `E + 4 ≤ 2 * V`. -/
theorem planar_triangle_free_edge_bound {D : Type} [Fintype D] [DecidableEq D] {M : CombMap D}
    (hM : IsPlanarMap D M) (h4 : ∀ d : D, 4 ≤ M.faceDeg d) :
    M.numE + 4 ≤ 2 * M.numV := by
  have heul := euler_formula_planarMap hM
  have hg := face_girth_bound M 4 h4
  omega

/-- **Kuratowski Non-Planarity Corollary (`K₅`)**:
    No planar map with face degrees `≥ 3` can have `V = 5` and `E = 10`. -/
theorem K5_not_planar {D : Type} [Fintype D] [DecidableEq D] {M : CombMap D}
    (hM : IsPlanarMap D M) (h3 : ∀ d : D, 3 ≤ M.faceDeg d)
    (hV : M.numV = 5) (hE : M.numE = 10) : False := by
  have h := planar_edge_bound hM h3; omega

/-- **Kuratowski Non-Planarity Corollary (`K_{3,3}`)**:
    No triangle-free planar map (face degrees `≥ 4`) can have `V = 6` and `E = 9`. -/
theorem K33_not_planar {D : Type} [Fintype D] [DecidableEq D] {M : CombMap D}
    (hM : IsPlanarMap D M) (h4 : ∀ d : D, 4 ≤ M.faceDeg d)
    (hV : M.numV = 6) (hE : M.numE = 9) : False := by
  have h := planar_triangle_free_edge_bound hM h4; omega

end CombMap


namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Combinatorial dual map `M*` exchanging vertex rotations `σ` and face boundaries `φ = σ * α`:
    `α* = α`, `σ* = φ = σ * α`, so `φ* = (σ * α) * α = σ`! -/
def dualMap (M : CombMap D) : CombMap D where
  α := M.α
  σ := M.φ
  α_inv := M.α_inv
  α_no_fp := M.α_no_fp

lemma dualMap_φ (M : CombMap D) : M.dualMap.φ = M.σ := by
  ext d; simp [dualMap, φ, Equiv.Perm.mul_apply, M.α_inv]

theorem dualMap_invariants (M : CombMap D) :
    M.dualMap.numV = M.numF ∧ M.dualMap.numE = M.numE ∧ M.dualMap.numF = M.numV :=
  ⟨rfl, rfl, by unfold numF; rw [M.dualMap_φ]; rfl⟩

theorem dualMap_euler {D : Type} [Fintype D] [DecidableEq D] {M : CombMap D}
    (hM : IsPlanarMap D M) :
    M.dualMap.numV + M.dualMap.numF = M.dualMap.numE + 2 := by
  obtain ⟨hV, hE, hF⟩ := M.dualMap_invariants
  have heul := euler_formula_planarMap hM
  omega

end CombMap

end CombinatorialEulerMap
