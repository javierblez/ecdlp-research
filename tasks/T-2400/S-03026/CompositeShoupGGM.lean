import Mathlib

/-!
# T-2400: Shoup Theorem 1 for Composite-Order and Cofactor Cyclic Groups (ZMod N)

Standalone Lean 4 + Mathlib formalization covering all four pillars of T-2400:
1. Explicit coset-fiber bijection `Fin m × ZMod p ≃ ZMod (m * p)` via `(c, y) ↦ c + m * y`,
   arbitrary affine-linear forms on `ZMod (m * p)`, and the exact coset-fiber collision
   dichotomy (`fiberColl = univ ∨ fiberColl.card ≤ 1`).
2. Per-coset bad-residue counting (`≤ (q + 2).choose 2`), constant collision-pattern
   equivalence outside `cosetBad`, and per-coset recovery bound (`≤ 1 + (q + 2).choose 2`).
3. Shoup (1997) Theorem 1 over arbitrary composite `ZMod N` (`N > 0`, prime `p ∣ N`):
   `unifSuccessProb ≤ (1 + (q + 2).choose 2) / p` (matching `Ω(√(P_max(N)))`), plus
   prime-power `ZMod (p ^ e)`, cofactor `N = h * r` (Curve25519 `h = 8`, Ed448 `h = 4`),
   and prime-order recovery corollaries.
4. Non-uniform composite-order coset-fiber top-K mass, conditional coset min-entropy,
   global min-entropy, and DORS conditional-leakage bounds.
-/

open Finset

namespace CompositeShoupGGM

/-! ## Pillar 1: Coset-Fiber Bijection & Exact Collision Dichotomy on `ZMod (m * p)` -/

section Pillar1

/-- Explicit coset-fiber map `(c, y) ↦ c + m * y` into `ZMod (m * p)`. -/
def cosetFiber (m p : ℕ) (c : Fin m) (y : ZMod p) : ZMod (m * p) :=
  ((c.val + m * y.val : ℕ) : ZMod (m * p))

/-- Explicit coset-fiber bijection `Fin m × ZMod p ≃ ZMod (m * p)` via `(c, y) ↦ c + m * y`. -/
noncomputable def cosetFiberEquiv (m p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    Fin m × ZMod p ≃ ZMod (m * p) := by
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt hp)⟩
  haveI : NeZero p := ⟨ne_of_gt hp⟩
  refine
    { toFun := fun x => cosetFiber m p x.1 x.2
      invFun := fun z => (⟨z.val % m, Nat.mod_lt _ hm⟩, ((z.val / m : ℕ) : ZMod p))
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨c, y⟩
    have hc : c.val < m := c.isLt
    have hy : y.val < p := ZMod.val_lt y
    have hlt : c.val + m * y.val < m * p := by nlinarith
    have hval : (cosetFiber m p c y).val = c.val + m * y.val := by
      unfold cosetFiber; exact ZMod.val_natCast_of_lt hlt
    ext
    · simp only [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · apply ZMod.val_injective
      simp only [hval, ZMod.val_natCast]
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc, zero_add, Nat.mod_eq_of_lt hy]
  · intro z
    have hz : z.val < m * p := ZMod.val_lt z
    have hdiv : z.val / m < p := Nat.div_lt_of_lt_mul hz
    have hdec : z.val % m + m * (z.val / m) = z.val := Nat.mod_add_div z.val m
    apply ZMod.val_injective
    unfold cosetFiber
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv]
    rw [hdec, Nat.mod_eq_of_lt hz]

theorem cosetFiberEquiv_apply (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (c : Fin m) (y : ZMod p) :
    cosetFiberEquiv m p hm hp (c, y) = ((c.val + m * y.val : ℕ) : ZMod (m * p)) := rfl

/-- Injectivity of `cosetFiber m p c` on each fixed coset `c : Fin m`. -/
lemma cosetFiber_injective (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (c : Fin m) :
    Function.Injective (cosetFiber m p c) := by
  intro y1 y2 h
  have h1 : cosetFiberEquiv m p hm hp (c, y1) = cosetFiberEquiv m p hm hp (c, y2) := h
  have h2 := (cosetFiberEquiv m p hm hp).injective h1
  exact congrArg Prod.snd h2

/-- Affine-linear form `z ↦ a + b * z` on `ZMod N`, represented by `(a, b)`. -/
abbrev LinForm (N : ℕ) := ZMod N × ZMod N

/-- Evaluation of an affine-linear form `L = (a, b)` at `z : ZMod N`. -/
def evalForm {N : ℕ} (L : LinForm N) (z : ZMod N) : ZMod N :=
  L.1 + L.2 * z

/-- Collision set of two affine-linear forms on `ZMod (m * p)` restricted to coset fiber `c`. -/
def fiberColl (m p : ℕ) [NeZero p] (c : Fin m) (L1 L2 : LinForm (m * p)) : Finset (ZMod p) :=
  univ.filter (fun y : ZMod p =>
    evalForm L1 (cosetFiber m p c y) = evalForm L2 (cosetFiber m p c y))

lemma mem_fiberColl {m p : ℕ} [NeZero p] {c : Fin m} {L1 L2 : LinForm (m * p)} {y : ZMod p} :
    y ∈ fiberColl m p c L1 L2 ↔
      evalForm L1 (cosetFiber m p c y) = evalForm L2 (cosetFiber m p c y) := by
  simp [fiberColl]

lemma cosetFiber_sub (m p : ℕ) (c : Fin m) (y1 y2 : ZMod p) :
    cosetFiber m p c y1 - cosetFiber m p c y2 =
      (m : ZMod (m * p)) * ((y1.val : ZMod (m * p)) - (y2.val : ZMod (m * p))) := by
  unfold cosetFiber
  push_cast
  ring

/-- **Pillar 1, exact coset-fiber collision dichotomy on `ZMod (m * p)`**:
for any `m > 0`, prime `p`, coset `c : Fin m`, and arbitrary affine-linear forms `L1, L2`
on `ZMod (m * p)`, either `L1` and `L2` collide on ALL `y : ZMod p` (`fiberColl = univ`)
or on AT MOST ONE `y : ZMod p` (`(fiberColl).card ≤ 1`). -/
theorem fiberColl_dichotomy (m p : ℕ) (hm : 0 < m) [Fact p.Prime]
    (c : Fin m) (L1 L2 : LinForm (m * p)) :
    fiberColl m p c L1 L2 = univ ∨ (fiberColl m p c L1 L2).card ≤ 1 := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt hp)⟩
  by_cases hle : (fiberColl m p c L1 L2).card ≤ 1
  · exact Or.inr hle
  · left
    have hgt : 1 < (fiberColl m p c L1 L2).card := lt_of_not_ge hle
    obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp hgt
    have he1 := mem_fiberColl.mp hy1
    have he2 := mem_fiberColl.mp hy2
    set Δa : ZMod (m * p) := L1.1 - L2.1
    set Δb : ZMod (m * p) := L1.2 - L2.2
    have hz1 : Δa + Δb * cosetFiber m p c y1 = 0 := by
      unfold evalForm at he1; linear_combination he1
    have hz2 : Δa + Δb * cosetFiber m p c y2 = 0 := by
      unfold evalForm at he2; linear_combination he2
    have hdiff : Δb * (cosetFiber m p c y1 - cosetFiber m p c y2) = 0 := by
      linear_combination hz1 - hz2
    rw [cosetFiber_sub] at hdiff
    have hprod_z :
        (((m : ℤ) * ((Δb.val : ℤ) * ((y1.val : ℤ) - (y2.val : ℤ))) : ℤ) : ZMod (m * p)) = 0 := by
      push_cast
      have hΔ : ((Δb.val : ℕ) : ZMod (m * p)) = Δb := ZMod.natCast_zmod_val Δb
      rw [hΔ]
      linear_combination hdiff
    have hdvd_mp : ((m * p : ℕ) : ℤ) ∣ (m : ℤ) * ((Δb.val : ℤ) * ((y1.val : ℤ) - (y2.val : ℤ))) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (m * p)).mp hprod_z
    have hdvd_p : (p : ℤ) ∣ (Δb.val : ℤ) * ((y1.val : ℤ) - (y2.val : ℤ)) := by
      push_cast at hdvd_mp
      exact (Int.mul_dvd_mul_iff_left (by exact_mod_cast ne_of_gt hm)).mp hdvd_mp
    have hmodp : ((Δb.val : ZMod p)) * (y1 - y2) = 0 := by
      have hz : (((Δb.val : ℤ) * ((y1.val : ℤ) - (y2.val : ℤ)) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p
      push_cast at hz
      rwa [ZMod.natCast_zmod_val y1, ZMod.natCast_zmod_val y2] at hz
    have hΔb_p : (Δb.val : ZMod p) = 0 :=
      (mul_eq_zero.mp hmodp).resolve_right (sub_ne_zero.mpr hne)
    have hp_dvd : p ∣ Δb.val := (ZMod.natCast_eq_zero_iff Δb.val p).mp hΔb_p
    have hmp_dvd : m * p ∣ m * Δb.val := Nat.mul_dvd_mul_left m hp_dvd
    have hmΔb : (m : ZMod (m * p)) * Δb = 0 := by
      have h0 : ((m * Δb.val : ℕ) : ZMod (m * p)) = 0 :=
        (ZMod.natCast_eq_zero_iff (m * Δb.val) (m * p)).mpr hmp_dvd
      push_cast at h0
      rwa [ZMod.natCast_zmod_val Δb] at h0
    ext y
    simp only [mem_fiberColl, mem_univ, iff_true]
    have hzy : Δa + Δb * cosetFiber m p c y = 0 := by
      have hsub := cosetFiber_sub m p c y y1
      have hstep : Δb * (cosetFiber m p c y - cosetFiber m p c y1) = 0 := by
        rw [hsub]
        calc Δb * ((m : ZMod (m * p)) * ((y.val : ZMod (m * p)) - (y1.val : ZMod (m * p))))
            = ((m : ZMod (m * p)) * Δb) * ((y.val : ZMod (m * p)) - (y1.val : ZMod (m * p))) := by ring
          _ = 0 := by rw [hmΔb, zero_mul]
      linear_combination hz1 + hstep
    unfold evalForm
    linear_combination hzy

end Pillar1

/-! ## Pillar 2: Coset Bad-Residue Counting, Constant Patterns & Per-Coset Recovery Bound -/

section Pillar2

lemma ordered_pairs_card (n : ℕ) :
    (univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)).card = n.choose 2 := by
  have hbij : (univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)).card =
      ((univ : Finset (Fin n)).powersetCard 2).card :=
    Finset.card_bij (fun ij _ => ({ij.1, ij.2} : Finset (Fin n)))
      (fun ij hij => by
        simp only [mem_filter, mem_univ, true_and] at hij
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hij)⟩)
      (fun p1 hp1 p2 hp2 heq => by
        simp only [mem_filter, mem_univ, true_and] at hp1 hp2
        have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by rw [← heq]; simp
        have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exfalso; exact ne_of_lt hp1 (h1a.trans h2a.symm)
        · exact Prod.ext h1a h2b
        · exfalso; omega
        · exfalso; exact ne_of_lt hp1 (h1b.trans h2b.symm))
      (fun s hs => by
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨x, y, hxy, rfl⟩
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), by simp [hlt], rfl⟩
        · exact ⟨(y, x), by simp [hgt], Finset.pair_comm y x⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Per-coset bad-residue set: union of all non-trivial (`≠ univ`) pair collisions on coset `c`. -/
noncomputable def cosetBad (m p q : ℕ) [NeZero p]
    (L : Fin (q + 2) → LinForm (m * p)) (c : Fin m) : Finset (ZMod p) :=
  let pairs := univ.filter (fun ij : Fin (q + 2) × Fin (q + 2) =>
    ij.1 < ij.2 ∧ fiberColl m p c (L ij.1) (L ij.2) ≠ univ)
  pairs.biUnion (fun ij => fiberColl m p c (L ij.1) (L ij.2))

/-- **Pillar 2, bad-residue counting**: at most `C(q + 2, 2)` residues in `ZMod p` are bad
on any coset `c : Fin m`. -/
theorem cosetBad_card_le (m p q : ℕ) (hm : 0 < m) [Fact p.Prime]
    (L : Fin (q + 2) → LinForm (m * p)) (c : Fin m) :
    (cosetBad m p q L c).card ≤ (q + 2).choose 2 := by
  let pairs := univ.filter (fun ij : Fin (q + 2) × Fin (q + 2) =>
    ij.1 < ij.2 ∧ fiberColl m p c (L ij.1) (L ij.2) ≠ univ)
  let allPairs := univ.filter (fun ij : Fin (q + 2) × Fin (q + 2) => ij.1 < ij.2)
  have hsub : pairs ⊆ allPairs := fun ij hij => by
    simp only [pairs, allPairs, mem_filter, mem_univ, true_and] at hij ⊢
    exact hij.1
  calc (cosetBad m p q L c).card
      ≤ ∑ ij ∈ pairs, (fiberColl m p c (L ij.1) (L ij.2)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ij ∈ pairs, 1 := Finset.sum_le_sum fun ij hij => by
        have hne : fiberColl m p c (L ij.1) (L ij.2) ≠ univ := by
          simp only [pairs, mem_filter, mem_univ, true_and] at hij; exact hij.2
        exact (fiberColl_dichotomy m p hm c (L ij.1) (L ij.2)).resolve_left hne
    _ = pairs.card := by simp
    _ ≤ allPairs.card := Finset.card_le_card hsub
    _ = (q + 2).choose 2 := ordered_pairs_card (q + 2)

/-- Collision-pattern equivalence predicate for two secrets `z1, z2 : ZMod N` under `L`. -/
def SamePattern {N q : ℕ} (L : Fin (q + 2) → LinForm N) (z1 z2 : ZMod N) : Prop :=
  ∀ i j : Fin (q + 2), evalForm (L i) z1 = evalForm (L j) z1 ↔
    evalForm (L i) z2 = evalForm (L j) z2

/-- **Pillar 2, constant collision-pattern equivalence outside `cosetBad`**:
any two residues `y1, y2 ∉ cosetBad` on the same coset `c` induce the exact same
collision pattern across all pairs `(i, j)`. -/
theorem samePattern_outside_cosetBad (m p q : ℕ) [NeZero p]
    (L : Fin (q + 2) → LinForm (m * p)) (c : Fin m)
    {y1 y2 : ZMod p} (hy1 : y1 ∉ cosetBad m p q L c) (hy2 : y2 ∉ cosetBad m p q L c) :
    SamePattern L (cosetFiber m p c y1) (cosetFiber m p c y2) := by
  have hlt_case : ∀ i j : Fin (q + 2), i < j →
      (evalForm (L i) (cosetFiber m p c y1) = evalForm (L j) (cosetFiber m p c y1) ↔
       evalForm (L i) (cosetFiber m p c y2) = evalForm (L j) (cosetFiber m p c y2)) := by
    intro i j hij
    by_cases hall : fiberColl m p c (L i) (L j) = univ
    · have h1 : y1 ∈ fiberColl m p c (L i) (L j) := by rw [hall]; exact mem_univ y1
      have h2 : y2 ∈ fiberColl m p c (L i) (L j) := by rw [hall]; exact mem_univ y2
      exact ⟨fun _ => mem_fiberColl.mp h2, fun _ => mem_fiberColl.mp h1⟩
    · have hnot1 : y1 ∉ fiberColl m p c (L i) (L j) := fun hmem =>
        hy1 (Finset.mem_biUnion.mpr ⟨(i, j), by simp [hij, hall], hmem⟩)
      have hnot2 : y2 ∉ fiberColl m p c (L i) (L j) := fun hmem =>
        hy2 (Finset.mem_biUnion.mpr ⟨(i, j), by simp [hij, hall], hmem⟩)
      exact ⟨fun h => absurd (mem_fiberColl.mpr h) hnot1,
             fun h => absurd (mem_fiberColl.mpr h) hnot2⟩
  intro i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hlt_case i j hlt
  · simp
  · simpa [eq_comm] using hlt_case j i hgt

/-- A generic-group algorithm respecting collision patterns of `L`. -/
def RespectsPattern {N q : ℕ} (L : Fin (q + 2) → LinForm N) (A : ZMod N → ZMod N) : Prop :=
  ∀ z1 z2 : ZMod N, SamePattern L z1 z2 → A z1 = A z2

/-- Per-coset success set `{y : ZMod p | A (c + m * y) = c + m * y}`. -/
def cosetSucc (m p : ℕ) [NeZero p] (A : ZMod (m * p) → ZMod (m * p)) (c : Fin m) :
    Finset (ZMod p) :=
  univ.filter (fun y : ZMod p => A (cosetFiber m p c y) = cosetFiber m p c y)

/-- **Pillar 2, per-coset recovery bound**: on every coset `c : Fin m`, any collision-pattern-
respecting `q`-query generic algorithm succeeds on at most `1 + C(q + 2, 2)` residues `y : ZMod p`. -/
theorem per_coset_recovery_bound (m p q : ℕ) (hm : 0 < m) [Fact p.Prime]
    (L : Fin (q + 2) → LinForm (m * p)) (A : ZMod (m * p) → ZMod (m * p))
    (hA : RespectsPattern L A) (c : Fin m) :
    (cosetSucc m p A c).card ≤ 1 + (q + 2).choose 2 := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  let goodSucc := (cosetSucc m p A c) \ (cosetBad m p q L c)
  have hgood_le : goodSucc.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y1 hy1 y2 hy2
    simp only [goodSucc, mem_sdiff, cosetSucc, mem_filter, mem_univ, true_and] at hy1 hy2
    have hpat := samePattern_outside_cosetBad m p q L c hy1.2 hy2.2
    have hAeq : A (cosetFiber m p c y1) = A (cosetFiber m p c y2) := hA _ _ hpat
    have hfib : cosetFiber m p c y1 = cosetFiber m p c y2 := by
      rw [← hy1.1, ← hy2.1, hAeq]
    exact cosetFiber_injective m p hm hp c hfib
  have hsub : cosetSucc m p A c ⊆ goodSucc ∪ cosetBad m p q L c := by
    intro y hy
    by_cases hb : y ∈ cosetBad m p q L c
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hb⟩)
  calc (cosetSucc m p A c).card
      ≤ (goodSucc ∪ cosetBad m p q L c).card := Finset.card_le_card hsub
    _ ≤ goodSucc.card + (cosetBad m p q L c).card := Finset.card_union_le _ _
    _ ≤ 1 + (q + 2).choose 2 := Nat.add_le_add hgood_le (cosetBad_card_le m p q hm L c)

end Pillar2

/-! ## Pillar 3: Shoup (1997) Theorem 1 over Composite `ZMod N`, Prime-Power & Cofactor Corollaries -/

section Pillar3

/-- Total success set `{z : ZMod N | A z = z}` in `ZMod N`. -/
def totalSucc {N : ℕ} [NeZero N] (A : ZMod N → ZMod N) : Finset (ZMod N) :=
  univ.filter (fun z : ZMod N => A z = z)

/-- Uniform success probability `|totalSucc A| / N` over `ZMod N`. -/
noncomputable def unifSuccessProb {N : ℕ} [NeZero N] (A : ZMod N → ZMod N) : ℚ :=
  ((totalSucc A).card : ℚ) / (N : ℚ)

lemma totalSucc_card_eq_sum_cosetSucc (m p : ℕ) (hm : 0 < m) (hp : 0 < p)
    [NeZero p] [NeZero (m * p)] (A : ZMod (m * p) → ZMod (m * p)) :
    (totalSucc A).card = ∑ c : Fin m, (cosetSucc m p A c).card := by
  unfold totalSucc cosetSucc
  rw [Finset.card_filter, ← Equiv.sum_comp (cosetFiberEquiv m p hm hp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.card_filter]
  rfl

/-- Shoup Theorem 1 for factored composite order `N = m * p`. -/
theorem shoup_theorem1_factored (m p q : ℕ) (hm : 0 < m) [Fact p.Prime]
    (L : Fin (q + 2) → LinForm (m * p)) (A : ZMod (m * p) → ZMod (m * p))
    (hA : RespectsPattern L A) :
    haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
    unifSuccessProb A ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) / (p : ℚ) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt hp)⟩
  have hcard : (totalSucc A).card ≤ m * (1 + (q + 2).choose 2) := by
    rw [totalSucc_card_eq_sum_cosetSucc m p hm hp A]
    calc ∑ c : Fin m, (cosetSucc m p A c).card
        ≤ ∑ _c : Fin m, (1 + (q + 2).choose 2) :=
          Finset.sum_le_sum fun c _ => per_coset_recovery_bound m p q hm L A hA c
      _ = m * (1 + (q + 2).choose 2) := by simp
  have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  unfold unifSuccessProb
  have hq : ((totalSucc A).card : ℚ) ≤ (m : ℚ) * ((1 + (q + 2).choose 2 : ℕ) : ℚ) := by
    exact_mod_cast hcard
  rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hmq hpq) hpq]
  nlinarith

/-- **Pillar 3, Shoup (1997) Theorem 1 for arbitrary composite order `N > 0` and any prime `p ∣ N`**:
any `q`-query collision-pattern-respecting generic algorithm on `ZMod N` succeeds with uniform
probability at most `(1 + C(q + 2, 2)) / p` (matching Pohlig-Hellman `Ω(√(P_max(N)))`). -/
theorem shoup_theorem1_composite {N p q : ℕ} (hN : 0 < N) [Fact p.Prime] (hdvd : p ∣ N)
    (L : Fin (q + 2) → LinForm N) (A : ZMod N → ZMod N) (hA : RespectsPattern L A) :
    haveI : NeZero N := ⟨ne_of_gt hN⟩
    unifSuccessProb A ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) / (p : ℚ) := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    simp [h0] at hN
  have hcomm : p * m = m * p := Nat.mul_comm p m
  let e : ZMod (m * p) ≃+* ZMod (p * m) := ZMod.ringEquivCongr hcomm.symm
  let L' : Fin (q + 2) → LinForm (m * p) := fun i => (e.symm (L i).1, e.symm (L i).2)
  let A' : ZMod (m * p) → ZMod (m * p) := fun z => e.symm (A (e z))
  have heval : ∀ i z, e (evalForm (L' i) z) = evalForm (L i) (e z) := fun i z => by
    simp [evalForm, L', map_add, map_mul]
  have hA' : RespectsPattern L' A' := by
    intro z1 z2 hpat
    have hpat' : SamePattern L (e z1) (e z2) := fun i j => by
      have h := hpat i j
      rw [← heval i z1, ← heval j z1, ← heval i z2, ← heval j z2]
      exact ⟨fun h1 => e.injective.eq_iff.mpr (h.mp (e.injective h1)),
             fun h2 => e.injective.eq_iff.mpr (h.mpr (e.injective h2))⟩
    simp only [A', hA _ _ hpat']
  haveI : NeZero (p * m) := ⟨ne_of_gt hN⟩
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
  have hcard : (totalSucc A).card = (totalSucc A').card := by
    unfold totalSucc
    refine Finset.card_bij (fun z _ => e.symm z)
      (fun z hz => by
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        simp [A', hz])
      (fun z1 _ z2 _ heq => e.symm.injective heq)
      (fun w hw => by
        simp only [mem_filter, mem_univ, true_and] at hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        simp only [mem_filter, mem_univ, true_and]
        have := congrArg e hw
        simpa [A'] using this)
  have hprob : unifSuccessProb A = unifSuccessProb A' := by
    unfold unifSuccessProb
    rw [hcard, hcomm]
  rw [hprob]
  exact shoup_theorem1_factored m p q hm L' A' hA'

/-- **Pillar 3, prime-power corollary (`N = p ^ e`, `e ≥ 1`)**:
the generic-group bound on `ZMod (p ^ e)` depends only on the base prime `p`, not `e`. -/
theorem shoup_prime_power {p e q : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (L : Fin (q + 2) → LinForm (p ^ e)) (A : ZMod (p ^ e) → ZMod (p ^ e))
    (hA : RespectsPattern L A) :
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero e (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
    unifSuccessProb A ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) / (p : ℚ) := by
  have hN : 0 < p ^ e := pow_pos (Fact.out : Nat.Prime p).pos e
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
  exact shoup_theorem1_composite hN hdvd L A hA

/-- **Pillar 3, cofactor invariance corollary (`N = h * r`, `h > 0`, `r` prime)**:
adding a cofactor `h` leaves the generic-group upper bound `(1 + C(q + 2, 2)) / r` invariant. -/
theorem shoup_cofactor_invariance {h r q : ℕ} (hh : 0 < h) [Fact r.Prime]
    (L : Fin (q + 2) → LinForm (h * r)) (A : ZMod (h * r) → ZMod (h * r))
    (hA : RespectsPattern L A) :
    haveI : NeZero (h * r) := ⟨Nat.mul_ne_zero (ne_of_gt hh) (ne_of_gt (Fact.out : Nat.Prime r).pos)⟩
    unifSuccessProb A ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) / (r : ℚ) :=
  shoup_theorem1_factored h r q hh L A hA

/-- **Pillar 3, Curve25519 cofactor `h = 8` corollary (`N = 8 * r`)**. -/
theorem shoup_curve25519_cofactor8 {r q : ℕ} [Fact r.Prime]
    (L : Fin (q + 2) → LinForm (8 * r)) (A : ZMod (8 * r) → ZMod (8 * r))
    (hA : RespectsPattern L A) :
    haveI : NeZero (8 * r) := ⟨Nat.mul_ne_zero (by norm_num) (ne_of_gt (Fact.out : Nat.Prime r).pos)⟩
    unifSuccessProb A ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) / (r : ℚ) :=
  shoup_cofactor_invariance (by norm_num : 0 < 8) L A hA

/-- **Pillar 3, Ed448 cofactor `h = 4` corollary (`N = 4 * r`)**. -/
theorem shoup_ed448_cofactor4 {r q : ℕ} [Fact r.Prime]
    (L : Fin (q + 2) → LinForm (4 * r)) (A : ZMod (4 * r) → ZMod (4 * r))
    (hA : RespectsPattern L A) :
    haveI : NeZero (4 * r) := ⟨Nat.mul_ne_zero (by norm_num) (ne_of_gt (Fact.out : Nat.Prime r).pos)⟩
    unifSuccessProb A ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) / (r : ℚ) :=
  shoup_cofactor_invariance (by norm_num : 0 < 4) L A hA

/-- **Pillar 3, prime-order Shoup recovery corollary (`N = r`, `p = r`)**. -/
theorem shoup_prime_order_recovery {r q : ℕ} [Fact r.Prime]
    (L : Fin (q + 2) → LinForm r) (A : ZMod r → ZMod r) (hA : RespectsPattern L A) :
    haveI : NeZero r := ⟨ne_of_gt (Fact.out : Nat.Prime r).pos⟩
    unifSuccessProb A ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) / (r : ℚ) :=
  shoup_theorem1_composite (Fact.out : Nat.Prime r).pos (dvd_refl r) L A hA

/-- **Pillar 3, `Ω(√p)` query-barrier form**:
achieving uniform success probability `≥ ε` over `ZMod N` with prime `p ∣ N` requires
`ε * p ≤ 1 + C(q + 2, 2)`. -/
theorem shoup_composite_query_barrier {N p q : ℕ} {ε : ℚ}
    (hN : 0 < N) [Fact p.Prime] (hdvd : p ∣ N)
    (L : Fin (q + 2) → LinForm N) (A : ZMod N → ZMod N) (hA : RespectsPattern L A)
    (hε : haveI : NeZero N := ⟨ne_of_gt hN⟩; ε ≤ unifSuccessProb A) :
    ε * (p : ℚ) ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) := by
  haveI : NeZero N := ⟨ne_of_gt hN⟩
  have hup := shoup_theorem1_composite hN hdvd L A hA
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  exact (le_div_iff₀ hpq).mp (le_trans hε hup)

end Pillar3

/-! ## Pillar 4: Non-Uniform Composite-Order Top-K, Conditional Coset Min-Entropy & DORS Bounds -/

section Pillar4

/-- Success probability of `A` under an arbitrary prior `μ : ZMod N → ℚ`. -/
def priorSuccessProb {N : ℕ} [NeZero N] (μ : ZMod N → ℚ) (A : ZMod N → ZMod N) : ℚ :=
  ∑ z ∈ totalSucc A, μ z

/-- Top-`K` subset mass of a nonnegative function `f : ZMod p → ℚ`. -/
def topKMass {p : ℕ} [NeZero p] (f : ZMod p → ℚ) (K : ℕ) : ℚ :=
  (univ.filter (fun S : Finset (ZMod p) => S.card ≤ K)).sup'
    ⟨∅, by simp⟩ (fun S => ∑ y ∈ S, f y)

/-- Per-coset maximum probability `max_{y : ZMod p} μ(c + m * y)`. -/
def cosetMaxProb (m p : ℕ) [NeZero p] (μ : ZMod (m * p) → ℚ) (c : Fin m) : ℚ :=
  univ.sup' univ_nonempty (fun y : ZMod p => μ (cosetFiber m p c y))

/-- Global maximum probability `max_{z : ZMod N} μ(z)` (min-entropy parameter `2^{-H_∞(μ)}`). -/
def globalMaxProb {N : ℕ} [NeZero N] (μ : ZMod N → ℚ) : ℚ :=
  univ.sup' univ_nonempty μ

lemma priorSuccessProb_eq_sum_cosets (m p : ℕ) (hm : 0 < m) (hp : 0 < p)
    [NeZero p] [NeZero (m * p)] (μ : ZMod (m * p) → ℚ) (A : ZMod (m * p) → ZMod (m * p)) :
    priorSuccessProb μ A = ∑ c : Fin m, ∑ y ∈ cosetSucc m p A c, μ (cosetFiber m p c y) := by
  unfold priorSuccessProb totalSucc cosetSucc
  rw [Finset.sum_filter, ← Equiv.sum_comp (cosetFiberEquiv m p hm hp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_filter]
  rfl

/-- **Pillar 4, non-uniform composite-order coset-fiber top-K mass bound**:
`priorSuccessProb μ A ≤ ∑ c, topKMass (fun y => μ(c + m * y)) (1 + C(q + 2, 2))`. -/
theorem composite_nonuniform_topK_bound (m p q : ℕ) (hm : 0 < m) [Fact p.Prime]
    (μ : ZMod (m * p) → ℚ) (L : Fin (q + 2) → LinForm (m * p))
    (A : ZMod (m * p) → ZMod (m * p)) (hA : RespectsPattern L A) :
    haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
    priorSuccessProb μ A ≤
      ∑ c : Fin m, topKMass (fun y => μ (cosetFiber m p c y)) (1 + (q + 2).choose 2) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt hp)⟩
  rw [priorSuccessProb_eq_sum_cosets m p hm hp μ A]
  refine Finset.sum_le_sum fun c _ => ?_
  unfold topKMass
  exact Finset.le_sup' (f := fun S : Finset (ZMod p) => ∑ y ∈ S, μ (cosetFiber m p c y))
    (Finset.mem_filter.mpr ⟨mem_univ _, per_coset_recovery_bound m p q hm L A hA c⟩)

lemma topKMass_le_mul_cosetMax (m p K : ℕ) [NeZero p]
    (μ : ZMod (m * p) → ℚ) (hμ : ∀ z, 0 ≤ μ z) (c : Fin m) :
    topKMass (fun y => μ (cosetFiber m p c y)) K ≤ (K : ℚ) * cosetMaxProb m p μ c := by
  unfold topKMass
  refine Finset.sup'_le _ _ fun S hS => ?_
  have hScard : S.card ≤ K := (Finset.mem_filter.mp hS).2
  have hmax_nn : 0 ≤ cosetMaxProb m p μ c := by
    obtain ⟨y0, hy0⟩ := (univ_nonempty : (univ : Finset (ZMod p)).Nonempty)
    exact le_trans (hμ _) (Finset.le_sup' (f := fun y => μ (cosetFiber m p c y)) hy0)
  calc ∑ y ∈ S, μ (cosetFiber m p c y)
      ≤ ∑ _y ∈ S, cosetMaxProb m p μ c :=
        Finset.sum_le_sum fun y _ => Finset.le_sup' (f := fun y => μ (cosetFiber m p c y)) (mem_univ y)
    _ = (S.card : ℚ) * cosetMaxProb m p μ c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℚ) * cosetMaxProb m p μ c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hmax_nn

/-- **Pillar 4, conditional coset min-entropy bound**:
`priorSuccessProb μ A ≤ (1 + C(q + 2, 2)) * ∑_c max_y μ(c + m * y)`. -/
theorem composite_conditional_coset_min_entropy_bound (m p q : ℕ) (hm : 0 < m) [Fact p.Prime]
    (μ : ZMod (m * p) → ℚ) (hμ : ∀ z, 0 ≤ μ z)
    (L : Fin (q + 2) → LinForm (m * p)) (A : ZMod (m * p) → ZMod (m * p))
    (hA : RespectsPattern L A) :
    haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
    priorSuccessProb μ A ≤
      ((1 + (q + 2).choose 2 : ℕ) : ℚ) * ∑ c : Fin m, cosetMaxProb m p μ c := by
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
  calc priorSuccessProb μ A
      ≤ ∑ c : Fin m, topKMass (fun y => μ (cosetFiber m p c y)) (1 + (q + 2).choose 2) :=
        composite_nonuniform_topK_bound m p q hm μ L A hA
    _ ≤ ∑ c : Fin m, ((1 + (q + 2).choose 2 : ℕ) : ℚ) * cosetMaxProb m p μ c :=
        Finset.sum_le_sum fun c _ => topKMass_le_mul_cosetMax m p (1 + (q + 2).choose 2) μ hμ c
    _ = ((1 + (q + 2).choose 2 : ℕ) : ℚ) * ∑ c : Fin m, cosetMaxProb m p μ c := by
        rw [← Finset.mul_sum]

/-- **Pillar 4, global min-entropy bound on `ZMod (m * p)`**:
`priorSuccessProb μ A ≤ (1 + C(q + 2, 2)) * m * max_z μ(z)`. -/
theorem composite_global_min_entropy_bound (m p q : ℕ) (hm : 0 < m) [Fact p.Prime]
    (μ : ZMod (m * p) → ℚ) (hμ : ∀ z, 0 ≤ μ z)
    (L : Fin (q + 2) → LinForm (m * p)) (A : ZMod (m * p) → ZMod (m * p))
    (hA : RespectsPattern L A) :
    haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
    priorSuccessProb μ A ≤
      ((1 + (q + 2).choose 2 : ℕ) : ℚ) * (m : ℚ) * globalMaxProb μ := by
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
  have hle : ∑ c : Fin m, cosetMaxProb m p μ c ≤ (m : ℚ) * globalMaxProb μ := by
    calc ∑ c : Fin m, cosetMaxProb m p μ c
        ≤ ∑ _c : Fin m, globalMaxProb μ := Finset.sum_le_sum fun c _ =>
          Finset.sup'_le _ _ fun y _ => Finset.le_sup' (f := μ) (mem_univ (cosetFiber m p c y))
      _ = (m : ℚ) * globalMaxProb μ := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc priorSuccessProb μ A
      ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) * ∑ c : Fin m, cosetMaxProb m p μ c :=
        composite_conditional_coset_min_entropy_bound m p q hm μ hμ L A hA
    _ ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) * ((m : ℚ) * globalMaxProb μ) :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    _ = ((1 + (q + 2).choose 2 : ℕ) : ℚ) * (m : ℚ) * globalMaxProb μ := by ring

/-- Composite coset-DORS guessing probability `∑_ℓ ∑_c max_y joint(c + m * y, ℓ)`. -/
def cosetDorsGuess (m p : ℕ) [NeZero p] {Λ : Type*} [Fintype Λ]
    (joint : ZMod (m * p) → Λ → ℚ) : ℚ :=
  ∑ ℓ : Λ, ∑ c : Fin m, cosetMaxProb m p (fun z => joint z ℓ) c

/-- Standard DORS average conditional min-entropy guessing probability `∑_ℓ max_z joint(z, ℓ)`. -/
def dorsGuess {N : ℕ} [NeZero N] {Λ : Type*} [Fintype Λ]
    (joint : ZMod N → Λ → ℚ) : ℚ :=
  ∑ ℓ : Λ, globalMaxProb (fun z => joint z ℓ)

/-- **Pillar 4, DORS conditional-leakage coset-fiber bound**:
with side-channel leakage `ℓ : Λ` and leakage-dependent `q`-query generic algorithms `A ℓ`,
`∑_ℓ priorSuccessProb (joint · ℓ) (A ℓ) ≤ (1 + C(q + 2, 2)) * cosetDorsGuess m p joint`. -/
theorem composite_dors_coset_bound (m p q : ℕ) (hm : 0 < m) [Fact p.Prime]
    {Λ : Type*} [Fintype Λ] (joint : ZMod (m * p) → Λ → ℚ)
    (hjoint : ∀ z ℓ, 0 ≤ joint z ℓ)
    (L : Λ → Fin (q + 2) → LinForm (m * p))
    (A : Λ → ZMod (m * p) → ZMod (m * p))
    (hA : ∀ ℓ, RespectsPattern (L ℓ) (A ℓ)) :
    haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
    (∑ ℓ : Λ, priorSuccessProb (fun z => joint z ℓ) (A ℓ)) ≤
      ((1 + (q + 2).choose 2 : ℕ) : ℚ) * cosetDorsGuess m p joint := by
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
  calc ∑ ℓ : Λ, priorSuccessProb (fun z => joint z ℓ) (A ℓ)
      ≤ ∑ ℓ : Λ, ((1 + (q + 2).choose 2 : ℕ) : ℚ) *
          ∑ c : Fin m, cosetMaxProb m p (fun z => joint z ℓ) c :=
        Finset.sum_le_sum fun ℓ _ =>
          composite_conditional_coset_min_entropy_bound m p q hm
            (fun z => joint z ℓ) (fun z => hjoint z ℓ) (L ℓ) (A ℓ) (hA ℓ)
    _ = ((1 + (q + 2).choose 2 : ℕ) : ℚ) * cosetDorsGuess m p joint := by
        unfold cosetDorsGuess; rw [← Finset.mul_sum]

/-- **Pillar 4, DORS global conditional min-entropy bound on `ZMod (m * p)`**:
`∑_ℓ priorSuccessProb (joint · ℓ) (A ℓ) ≤ (1 + C(q + 2, 2)) * m * dorsGuess joint`. -/
theorem composite_dors_global_bound (m p q : ℕ) (hm : 0 < m) [Fact p.Prime]
    {Λ : Type*} [Fintype Λ] (joint : ZMod (m * p) → Λ → ℚ)
    (hjoint : ∀ z ℓ, 0 ≤ joint z ℓ)
    (L : Λ → Fin (q + 2) → LinForm (m * p))
    (A : Λ → ZMod (m * p) → ZMod (m * p))
    (hA : ∀ ℓ, RespectsPattern (L ℓ) (A ℓ)) :
    haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
    (∑ ℓ : Λ, priorSuccessProb (fun z => joint z ℓ) (A ℓ)) ≤
      ((1 + (q + 2).choose 2 : ℕ) : ℚ) * (m : ℚ) * dorsGuess joint := by
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
  calc ∑ ℓ : Λ, priorSuccessProb (fun z => joint z ℓ) (A ℓ)
      ≤ ∑ ℓ : Λ, ((1 + (q + 2).choose 2 : ℕ) : ℚ) * (m : ℚ) *
          globalMaxProb (fun z => joint z ℓ) :=
        Finset.sum_le_sum fun ℓ _ =>
          composite_global_min_entropy_bound m p q hm
            (fun z => joint z ℓ) (fun z => hjoint z ℓ) (L ℓ) (A ℓ) (hA ℓ)
    _ = ((1 + (q + 2).choose 2 : ℕ) : ℚ) * (m : ℚ) * dorsGuess joint := by
        unfold dorsGuess; rw [← Finset.mul_sum]

/-- No-leakage specialization (`Λ = Unit`): `cosetDorsGuess` reduces to conditional coset
min-entropy and `dorsGuess` reduces to global min-entropy. -/
theorem dors_unit_specialization (m p : ℕ) (hm : 0 < m) [Fact p.Prime]
    (μ : ZMod (m * p) → ℚ) :
    haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
    cosetDorsGuess m p (fun z (_ : Unit) => μ z) = ∑ c : Fin m, cosetMaxProb m p μ c ∧
    dorsGuess (fun z (_ : Unit) => μ z) = globalMaxProb μ := by
  haveI : NeZero (m * p) := ⟨Nat.mul_ne_zero (ne_of_gt hm) (ne_of_gt (Fact.out : Nat.Prime p).pos)⟩
  exact ⟨by unfold cosetDorsGuess; exact Fintype.sum_unique _,
         by unfold dorsGuess; exact Fintype.sum_unique _⟩

end Pillar4

end CompositeShoupGGM
