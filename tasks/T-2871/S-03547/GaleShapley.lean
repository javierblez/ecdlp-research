import Mathlib

/-!
# Gale-Shapley Stable Marriage Theorem (1962), Proposer-Optimality, & Receiver-Pessimality

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `gale_shapley_stable_matching`: **Gale-Shapley Theorem (1962)** — for every `n : ℕ` and every
   strict preference profile `(mRank, wRank)` on `Fin n` (smaller rank = strictly preferred),
   the Deferred Acceptance algorithm terminates at a bijection `μ : Fin n ≃ Fin n` that is
   **stable** (admits no blocking pair `(m, w)` simultaneously preferring each other to their
   assigned partners).
2. **Proposer-Optimality**: The Gale-Shapley matching `μ` is simultaneously optimal for EVERY
   proposer: for EVERY stable matching `μ'` and EVERY `m : Fin n`, `mRank m (μ m) ≤ mRank m (μ' m)`.
3. **Receiver-Pessimality**: The Gale-Shapley matching `μ` is simultaneously pessimal for EVERY
   receiver: for EVERY stable matching `μ'` and EVERY `w : Fin n`,
   `wRank w (μ'.symm w) ≤ wRank w (μ.symm w)`.
-/

namespace GaleShapley

open Finset

/-- A matching `μ : Fin n ≃ Fin n` is **stable** if no pair `(m, w)` strictly prefers each other
    over their assigned partners `μ m` and `μ.symm w`. -/
def IsStable {n : ℕ} (mRank wRank : Fin n → Fin n ≃ Fin n) (μ : Fin n ≃ Fin n) : Prop :=
  ∀ (m w : Fin n), ¬ (mRank m w < mRank m (μ m) ∧ wRank w m < wRank w (μ.symm w))

/-- Deferred-acceptance state invariants for proposal-index vector `idx : Fin n → Fin n`:
    1. Every woman `w` who has rejected man `m` (`(mRank m w).val < (idx m).val`) currently has
       a proposer `m'` she strictly prefers to `m`.
    2. No man `m` has ever been rejected by a valid stable partner `w = μ' m`. -/
private def DAInv {n : ℕ} (mRank wRank : Fin n → Fin n ≃ Fin n) (idx : Fin n → Fin n) : Prop :=
  let prop : Fin n → Fin n := fun m => (mRank m).symm (idx m)
  (∀ m w : Fin n, mRank m w < idx m → ∃ m' : Fin n, prop m' = w ∧ wRank w m' < wRank w m) ∧
  (∀ (μ' : Fin n ≃ Fin n), IsStable mRank wRank μ' → ∀ m : Fin n, idx m ≤ mRank m (μ' m))

/-- Single deferred-acceptance rejection step: if `prop` is not injective, pick a rejected man `m`
    and increment `idx m` by `1` (which stays `< n` by Pigeonhole!), preserving `DAInv` and
    strictly decreasing `∑ m, (n - 1 - (idx m).val)`. -/
private lemma da_step_or_done {n : ℕ} (mRank wRank : Fin n → Fin n ≃ Fin n)
    (idx : Fin n → Fin n) (hinv : DAInv mRank wRank idx) :
    Function.Injective (fun m => (mRank m).symm (idx m)) ∨
    ∃ idx' : Fin n → Fin n,
      DAInv mRank wRank idx' ∧
      (∑ m : Fin n, (n - 1 - (idx' m).val)) < (∑ m : Fin n, (n - 1 - (idx m).val)) := by
  let prop : Fin n → Fin n := fun m => (mRank m).symm (idx m)
  by_cases hinj : Function.Injective prop
  · exact Or.inl hinj
  · right
    -- Some woman w₀ has at least two proposers; let m_best be her most preferred proposer
    have hcoll : ∃ m₁ m₂ : Fin n, m₁ ≠ m₂ ∧ prop m₁ = prop m₂ := by
      by_contra hall
      push Not at hall
      exact hinj fun a b hab => by by_contra hne; exact hall a b hne hab
    obtain ⟨m₁, m₂, hm12, hprop12⟩ := hcoll
    let w₀ : Fin n := prop m₁
    let S : Finset (Fin n) := Finset.univ.filter fun m => prop m = w₀
    have hm1S : m₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hm2S : m₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprop12.symm⟩
    obtain ⟨m_best, hmb_S, hmb_min⟩ := Finset.exists_min_image S (fun m => wRank w₀ m) ⟨m₁, hm1S⟩
    -- Pick a rejected man m₀ ∈ S with m₀ ≠ m_best
    have hex_rej : ∃ m₀ ∈ S, m₀ ≠ m_best := by
      by_cases h1 : m₁ = m_best
      · exact ⟨m₂, hm2S, fun h => hm12 (h1.trans h.symm)⟩
      · exact ⟨m₁, hm1S, h1⟩
    obtain ⟨m₀, hm0_S, hm0_ne⟩ := hex_rej
    have hprop_m0 : prop m₀ = w₀ := (Finset.mem_filter.mp hm0_S).2
    have hprop_mb : prop m_best = w₀ := (Finset.mem_filter.mp hmb_S).2
    have hmb_lt_m0 : wRank w₀ m_best < wRank w₀ m₀ := by
      have hle : wRank w₀ m_best ≤ wRank w₀ m₀ := hmb_min m₀ hm0_S
      have hne : wRank w₀ m_best ≠ wRank w₀ m₀ := fun h => hm0_ne ((wRank w₀).injective h).symm
      exact lt_of_le_of_ne hle hne
    -- Prove (idx m₀).val + 1 < n by Pigeonhole!
    have hlt_n : (idx m₀).val + 1 < n := by
      by_contra hge
      have hlast : (idx m₀).val = n - 1 := by omega
      -- Every woman w has a proposer m' ≠ m₀!
      have hall_held : ∀ w : Fin n, ∃ m' : Fin n, m' ≠ m₀ ∧ prop m' = w := by
        intro w
        by_cases hww : w = w₀
        · subst hww; exact ⟨m_best, hm0_ne.symm, hprop_mb⟩
        · have hr_lt : mRank m₀ w < idx m₀ := by
            have hne_r : mRank m₀ w ≠ idx m₀ := by
              intro heq
              have : w = prop m₀ := by
                dsimp only [prop]
                rw [← heq, Equiv.symm_apply_apply]
              exact hww (this.trans hprop_m0)
            have hval_ne : (mRank m₀ w).val ≠ (idx m₀).val := fun h => hne_r (Fin.ext h)
            change (mRank m₀ w).val < (idx m₀).val
            omega
          obtain ⟨m', hm'_prop, _⟩ := hinv.1 m₀ w hr_lt
          have hm'_ne : m' ≠ m₀ := fun h => hww (hm'_prop.symm.trans (h ▸ hprop_m0))
          exact ⟨m', hm'_ne, hm'_prop⟩
      have hsurj : Finset.univ ⊆ (Finset.univ.erase m₀).image prop := by
        intro w _
        obtain ⟨m', hm'_ne, hm'_prop⟩ := hall_held w
        exact Finset.mem_image.mpr ⟨m', Finset.mem_erase.mpr ⟨hm'_ne, Finset.mem_univ _⟩, hm'_prop⟩
      have hcard := Finset.card_le_card hsurj
      have himg_le := Finset.card_image_le (f := prop) (s := Finset.univ.erase m₀)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      rw [Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, Fintype.card_fin] at himg_le
      omega
    -- Define updated idx' incrementing only m₀
    let next0 : Fin n := ⟨(idx m₀).val + 1, hlt_n⟩
    let idx' : Fin n → Fin n := Function.update idx m₀ next0
    let prop' : Fin n → Fin n := fun m => (mRank m).symm (idx' m)
    have hprop'_ne : ∀ m : Fin n, m ≠ m₀ → prop' m = prop m := by
      intro m hne
      dsimp only [prop', prop, idx']
      rw [Function.update_of_ne hne]
    refine ⟨idx', ⟨?_, ?_⟩, ?_⟩
    · -- Invariant 1 preserved!
      intro m w hlt
      by_cases hmm0 : m = m₀
      · subst hmm0
        dsimp only [idx'] at hlt
        rw [Function.update_self] at hlt
        have hlt_val : (mRank m w).val < (idx m).val + 1 := hlt
        by_cases heq : (mRank m w).val = (idx m).val
        · -- Newly rejected woman w = prop m = w₀! m_best is still at w₀ and strictly beats m!
          have hidx_eq : mRank m w = idx m := Fin.ext heq
          have hw_eq : w = w₀ := by
            have : w = prop m := by dsimp only [prop]; rw [← hidx_eq, Equiv.symm_apply_apply]
            exact this.trans hprop_m0
          subst hw_eq
          exact ⟨m_best, (hprop'_ne m_best hm0_ne.symm).trans hprop_mb, hmb_lt_m0⟩
        · have hprev : mRank m w < idx m := by change (mRank m w).val < (idx m).val; omega
          obtain ⟨m', hm'_prop, hm'_lt⟩ := hinv.1 m w hprev
          by_cases hm'0 : m' = m
          · subst hm'0; exact (lt_irrefl _ hm'_lt).elim
          · exact ⟨m', (hprop'_ne m' hm'0).trans hm'_prop, hm'_lt⟩
      · dsimp only [idx'] at hlt
        rw [Function.update_of_ne hmm0] at hlt
        obtain ⟨m', hm'_prop, hm'_lt⟩ := hinv.1 m w hlt
        by_cases hm'0 : m' = m₀
        · -- m' was m₀ proposing to w = w₀; replace by m_best who is EVEN BETTER than m₀!
          subst hm'0
          have hw_eq : w = w₀ := hm'_prop.symm.trans hprop_m0
          subst hw_eq
          exact ⟨m_best, (hprop'_ne m_best hm0_ne.symm).trans hprop_mb, lt_trans hmb_lt_m0 hm'_lt⟩
        · exact ⟨m', (hprop'_ne m' hm'0).trans hm'_prop, hm'_lt⟩
    · -- Invariant 2 (Proposer-Optimality) preserved!
      intro μ' hstab m
      by_cases hmm0 : m = m₀
      · subst hmm0
        dsimp only [idx']
        rw [Function.update_self]
        have hle_prev : idx m ≤ mRank m (μ' m) := hinv.2 μ' hstab m
        -- Prove mRank m (μ' m) ≠ idx m (i.e. μ' m ≠ w₀) because (m_best, w₀) would block μ'!
        have hne_w0 : μ' m ≠ w₀ := by
          intro hmu_w0
          have hmb_le : idx m_best ≤ mRank m_best (μ' m_best) := hinv.2 μ' hstab m_best
          have hmb_w0 : mRank m_best w₀ = idx m_best := by
            rw [← hprop_mb]; exact Equiv.apply_symm_apply _ _
          have hmb_ne_w0 : μ' m_best ≠ w₀ := fun h => hm0_ne (μ'.injective (hmu_w0.trans h.symm))
          have hmb_lt_w : mRank m_best w₀ < mRank m_best (μ' m_best) := by
            rw [hmb_w0]
            refine lt_of_le_of_ne hmb_le ?_
            intro heq
            exact hmb_ne_w0 ((mRank m_best).injective (hmb_w0.trans heq).symm)
          have hsymm_eq : μ'.symm w₀ = m := by rw [← hmu_w0, Equiv.symm_apply_apply]
          have hblock : mRank m_best w₀ < mRank m_best (μ' m_best) ∧
              wRank w₀ m_best < wRank w₀ (μ'.symm w₀) := ⟨hmb_lt_w, by rwa [hsymm_eq]⟩
          exact hstab m_best w₀ hblock
        have hne_rank : idx m ≠ mRank m (μ' m) := by
          intro heq
          have : prop m = μ' m := by dsimp only [prop]; rw [heq, Equiv.symm_apply_apply]
          exact hne_w0 (this.symm.trans hprop_m0)
        have hlt_prev : (idx m).val < (mRank m (μ' m)).val :=
          lt_of_le_of_ne hle_prev (fun h => hne_rank (Fin.ext h))
        change (idx m).val + 1 ≤ (mRank m (μ' m)).val
        omega
      · dsimp only [idx']
        rw [Function.update_of_ne hmm0]
        exact hinv.2 μ' hstab m
    · -- Potential ∑ (n - 1 - idx m) strictly decreases!
      rw [← Finset.add_sum_erase Finset.univ (fun m => n - 1 - (idx' m).val) (Finset.mem_univ m₀),
          ← Finset.add_sum_erase Finset.univ (fun m => n - 1 - (idx m).val) (Finset.mem_univ m₀)]
      have hrest : ∑ m ∈ Finset.univ.erase m₀, (n - 1 - (idx' m).val) =
          ∑ m ∈ Finset.univ.erase m₀, (n - 1 - (idx m).val) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        dsimp only [idx']
        rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
      rw [hrest]
      have hm0_val : (idx' m₀).val = (idx m₀).val + 1 := by
        dsimp only [idx']; rw [Function.update_self]
      rw [hm0_val]
      omega

/-- **Gale-Shapley Stable Marriage, Proposer-Optimality, & Receiver-Pessimality Theorem (1962)**
    (proved 100% from scratch):
    For every `n : ℕ` and strict preference profile `(mRank, wRank)` on `Fin n`, there exists a
    bijection `μ : Fin n ≃ Fin n` such that:
    1. `IsStable mRank wRank μ` (no blocking pair);
    2. **Proposer-Optimal**: for every stable matching `μ'` and every `m`, `mRank m (μ m) ≤ mRank m (μ' m)`;
    3. **Receiver-Pessimal**: for every stable matching `μ'` and every `w`, `wRank w (μ'.symm w) ≤ wRank w (μ.symm w)`. -/
theorem gale_shapley_stable_matching {n : ℕ} (mRank wRank : Fin n → Fin n ≃ Fin n) :
    ∃ μ : Fin n ≃ Fin n,
      IsStable mRank wRank μ ∧
      (∀ μ' : Fin n ≃ Fin n, IsStable mRank wRank μ' → ∀ m : Fin n, mRank m (μ m) ≤ mRank m (μ' m)) ∧
      (∀ μ' : Fin n ≃ Fin n, IsStable mRank wRank μ' → ∀ w : Fin n, wRank w (μ'.symm w) ≤ wRank w (μ.symm w)) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨Equiv.refl _, fun m => Fin.elim0 m, fun _ _ m => Fin.elim0 m, fun _ _ w => Fin.elim0 w⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  -- Terminate DA by strong induction on potential ∑ (n - 1 - idx m)
  have hterm : ∀ (P : ℕ) (idx : Fin n → Fin n),
      DAInv mRank wRank idx → (∑ m : Fin n, (n - 1 - (idx m).val)) = P →
      ∃ idx_f : Fin n → Fin n,
        DAInv mRank wRank idx_f ∧ Function.Injective (fun m => (mRank m).symm (idx_f m)) := by
    intro P
    induction P using Nat.strong_induction_on with
    | ind P ih =>
      intro idx hinv hP
      rcases da_step_or_done mRank wRank idx hinv with hinj | ⟨idx', hinv', hlt⟩
      · exact ⟨idx, hinv, hinj⟩
      · exact ih _ (hP ▸ hlt) idx' hinv' rfl
  let idx0 : Fin n → Fin n := fun _ => ⟨0, hn_pos⟩
  have hinv0 : DAInv mRank wRank idx0 := by
    refine ⟨?_, ?_⟩
    · intro m w hlt
      change (mRank m w).val < 0 at hlt
      omega
    · intro _ _ m
      exact Nat.zero_le _
  obtain ⟨idx_f, hinv_f, hinj_f⟩ := hterm _ idx0 hinv0 rfl
  let prop_f : Fin n → Fin n := fun m => (mRank m).symm (idx_f m)
  have hbij : Function.Bijective prop_f := (Fintype.bijective_iff_injective_and_card prop_f).mpr ⟨hinj_f, rfl⟩
  let μ : Fin n ≃ Fin n := Equiv.ofBijective prop_f hbij
  have hμ_apply : ∀ m : Fin n, μ m = prop_f m := fun _ => rfl
  have hμ_rank : ∀ m : Fin n, mRank m (μ m) = idx_f m := fun m => Equiv.apply_symm_apply _ _
  have hstab : IsStable mRank wRank μ := by
    intro m w ⟨hm_pref, hw_pref⟩
    rw [hμ_rank m] at hm_pref
    obtain ⟨m', hm'_prop, hm'_lt⟩ := hinv_f.1 m w hm_pref
    have hm'_eq : m' = μ.symm w := by
      apply μ.injective
      rw [Equiv.apply_symm_apply]
      exact hm'_prop
    rw [hm'_eq] at hm'_lt
    exact lt_asymm hw_pref hm'_lt
  have hopt : ∀ μ' : Fin n ≃ Fin n, IsStable mRank wRank μ' → ∀ m : Fin n, mRank m (μ m) ≤ mRank m (μ' m) := by
    intro μ' hstab' m
    rw [hμ_rank m]
    exact hinv_f.2 μ' hstab' m
  have hpess : ∀ μ' : Fin n ≃ Fin n, IsStable mRank wRank μ' → ∀ w : Fin n,
      wRank w (μ'.symm w) ≤ wRank w (μ.symm w) := by
    intro μ' hstab' w
    by_contra hgt
    have hlt : wRank w (μ.symm w) < wRank w (μ'.symm w) := not_le.mp hgt
    let m : Fin n := μ.symm w
    have hμm : μ m = w := Equiv.apply_symm_apply μ w
    have hne : μ' m ≠ w := by
      intro heq
      have : μ'.symm w = m := by rw [← heq, Equiv.symm_apply_apply]
      rw [this] at hlt
      exact lt_irrefl _ hlt
    have hm_le : mRank m w ≤ mRank m (μ' m) := by
      rw [← hμm]; exact hopt μ' hstab' m
    have hm_lt : mRank m w < mRank m (μ' m) :=
      lt_of_le_of_ne hm_le fun heq => hne ((mRank m).injective heq).symm
    exact hstab' m w ⟨hm_lt, hlt⟩
  exact ⟨μ, hstab, hopt, hpess⟩

end GaleShapley
