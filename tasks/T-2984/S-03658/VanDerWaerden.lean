import Mathlib

/-!
# Van der Waerden's Theorem on Monochromatic Arithmetic Progressions (1927)

We formalize **Bartel Leendert van der Waerden's Theorem (1927)** 100% from scratch in standalone
Lean 4 + Mathlib using the classical **color-focusing fan induction** (Khinchin / Graham-Rothschild-Spencer),
together with the explicit small Van der Waerden lower/upper witnesses (`W(2, 3) = 9` exact!).

## Main Formalized Theorems (Zero `sorry`, Standard Axioms Only)
1. `HasMonoAP c k W`: Existence of a monochromatic `k`-term arithmetic progression
   `a, a + d, ..., a + (k - 1) * d` with `1 ≤ d` and `a + (k - 1) * d < W`.
2. `HasStrongMonoAP c k W`: Slightly strengthened inductive form requiring `a + k * d < W`
   (which cleanly guarantees the focus block `b₀ + k * D < N` at every step of the color-focusing recursion!).
3. `IsColorFocusedFan c k m W`: Existence of a focus `x < W`, `m` pairwise distinct colors
   `γ : Fin m → Fin r`, and positive steps `d : Fin m → ℕ` such that for every `t : Fin m`,
   `k * d t ≤ x` and all `k` backward points `x - (j + 1) * d t` (`j < k`) have color `γ t`.
4. `exists_color_focused_fan_or_ap`: Core double induction proving that for every `k ≥ 1`, `r ≥ 1`,
   and `m : ℕ`, if `W(r', k)` exists for all `r' ≥ 1`, then there exists `F(r, k, m)` guaranteeing
   either a strong monochromatic `(k + 1)`-AP or a color-focused `m`-fan of length `k`.
5. `van_der_waerden_theorem`: **Van der Waerden's Theorem (1927)** — for EVERY `r ≥ 1` and `k ≥ 1`,
   there exists `W : ℕ` such that EVERY `r`-coloring `c : ℕ → Fin r` contains a monochromatic
   `k`-term arithmetic progression inside `{0, ..., W - 1}`!
6. `van_der_waerden_finite_interval`: Equivalent formulation on finite domains `Fin W → Fin r`.
7. `van_der_waerden_infinite`: Infinite corollary — every finite coloring of `ℕ` contains arbitrarily
   long monochromatic arithmetic progressions.
8. `vdw_two_three_lower`: Explicit witness coloring `[0, 0, 1, 1, 0, 0, 1, 1]` proving `W(2, 3) > 8`.
9. `vdw_two_three_exact`: Exact determination `W(2, 3) = 9` — EVERY 2-coloring of `{0, ..., 8}`
   contains a monochromatic 3-term arithmetic progression (proved explicitly by structured case analysis!).
-/

namespace VanDerWaerden

open Finset

/-- A coloring `c : ℕ → α` has a monochromatic `k`-term arithmetic progression inside `[0, W)`:
    there exist `a, d : ℕ` (`1 ≤ d`) and `γ : α` with `a + (k - 1) * d < W` and
    `c (a + j * d) = γ` for all `j < k`. -/
def HasMonoAP {α : Type*} (c : ℕ → α) (k W : ℕ) : Prop :=
  ∃ (a d : ℕ) (γ : α), 1 ≤ d ∧ a + (k - 1) * d < W ∧ ∀ j < k, c (a + j * d) = γ

/-- Strengthened inductive predicate requiring room for one extra step (`a + k * d < W`),
    which guarantees the focus block `b₀ + k * D` stays inside `[0, N)` in block colorings. -/
def HasStrongMonoAP {α : Type*} (c : ℕ → α) (k W : ℕ) : Prop :=
  ∃ (a d : ℕ) (γ : α), 1 ≤ d ∧ a + k * d < W ∧ ∀ j < k, c (a + j * d) = γ

private lemma hasMonoAP_of_strong {α : Type*} {c : ℕ → α} {k W : ℕ}
    (h : HasStrongMonoAP c k W) : HasMonoAP c k W := by
  obtain ⟨a, d, γ, hd, hlt, hcol⟩ := h
  refine ⟨a, d, γ, hd, ?_, hcol⟩
  have hle : (k - 1) * d ≤ k * d := Nat.mul_le_mul_right d (Nat.sub_le k 1)
  omega

/-- A color-focused `m`-fan of ray length `k` inside `[0, W)`:
    a focus `x < W`, `m` pairwise distinct colors `γ : Fin m → Fin r`, and positive steps `d : Fin m → ℕ`
    such that for every `t : Fin m`, `k * d t ≤ x` and `c (x - (j + 1) * d t) = γ t` for all `j < k`. -/
def IsColorFocusedFan {r : ℕ} (c : ℕ → Fin r) (k m W : ℕ) : Prop :=
  ∃ (x : ℕ) (γ : Fin m → Fin r) (d : Fin m → ℕ),
    x < W ∧
    Function.Injective γ ∧
    (∀ t : Fin m, 1 ≤ d t ∧ k * d t ≤ x) ∧
    (∀ t : Fin m, ∀ j < k, c (x - (j + 1) * d t) = γ t)

private lemma strongMonoAP_of_equiv {α β : Type*} (e : α ≃ β) {c : ℕ → α} {k W : ℕ}
    (h : HasStrongMonoAP (fun n => e (c n)) k W) : HasStrongMonoAP c k W := by
  obtain ⟨a, d, γ, hd, hlt, hcol⟩ := h
  refine ⟨a, d, e.symm γ, hd, hlt, fun j hj => ?_⟩
  have := hcol j hj
  exact e.injective (by simpa using this)

private lemma strongMonoAP_shift {α : Type*} {c : ℕ → α} {k M shift W : ℕ}
    (h : HasStrongMonoAP (fun i => c (shift + i)) k M) (hW : shift + M ≤ W) :
    HasStrongMonoAP c k W := by
  obtain ⟨a, d, γ, hd, hlt, hcol⟩ := h
  refine ⟨shift + a, d, γ, hd, by omega, fun j hj => ?_⟩
  have harg : shift + a + j * d = shift + (a + j * d) := by omega
  rw [harg]
  exact hcol j hj

/-- **Core Color-Focusing Fan Induction**:
    Assuming strong Van der Waerden numbers exist for progression length `k ≥ 1` across ALL finite
    color counts `r' ≥ 1`, then for every `r ≥ 1` and every `m : ℕ` there exists `F : ℕ` such that
    every `r`-coloring `c : ℕ → Fin r` has EITHER a strong monochromatic `(k + 1)`-AP inside `[0, F)`
    OR a color-focused `m`-fan of length `k` with focus `< F`. -/
theorem exists_color_focused_fan_or_ap {k : ℕ} (hk : 1 ≤ k)
    (hIH : ∀ r' : ℕ, 1 ≤ r' → ∃ N : ℕ, ∀ c' : ℕ → Fin r', HasStrongMonoAP c' k N)
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ m : ℕ, ∃ F : ℕ, 1 ≤ F ∧ ∀ c : ℕ → Fin r,
      HasStrongMonoAP c (k + 1) F ∨ IsColorFocusedFan c k m F := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, le_rfl, fun _ => Or.inr ?_⟩
    exact ⟨0, fun t => t.elim0, fun t => t.elim0, Nat.zero_lt_one,
      fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  | succ m ihm =>
    obtain ⟨M, hM1, hM⟩ := ihm
    -- Number of possible length-M block colorings is r^M ≥ 1
    have hcard_pos : 1 ≤ Fintype.card (Fin M → Fin r) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.one_le_pow M r hr
    obtain ⟨N, hN⟩ := hIH (Fintype.card (Fin M → Fin r)) hcard_pos
    -- Take F = M * N + M + 1 so both focus X < M * N + M and (k+1)-AP extension a + (k+1)*d < F!
    refine ⟨M * N + M + 1, by omega, fun c => ?_⟩
    -- Define the block coloring B : ℕ → (Fin M → Fin r)
    let B : ℕ → (Fin M → Fin r) := fun b i => c (b * M + i.1)
    let e := Fintype.equivFin (Fin M → Fin r)
    have hblock_ap : HasStrongMonoAP B k N :=
      strongMonoAP_of_equiv e (hN (fun b => e (B b)))
    obtain ⟨b₀, D, blk, hD1, hbD_lt, hB_eq⟩ := hblock_ap
    -- Every block b₀ + q * D for q < k has identical entries to block b₀!
    have hblk_same : ∀ q < k, ∀ i < M, c ((b₀ + q * D) * M + i) = c (b₀ * M + i) := by
      intro q hq i hi
      have hq_eq : B (b₀ + q * D) = blk := hB_eq q hq
      have h0_eq : B b₀ = blk := by
        have := hB_eq 0 (by omega)
        simpa using this
      have hsame : B (b₀ + q * D) = B b₀ := hq_eq.trans h0_eq.symm
      exact congrArg (fun f => f ⟨i, hi⟩) hsame
    -- Apply inner IH to block b₀ (shifted coloring i ↦ c (b₀ * M + i))
    rcases hM (fun i => c (b₀ * M + i)) with hAP_in_blk | hfan
    · -- Case 1: Block b₀ already contains a strong monochromatic (k+1)-AP!
      left
      have hb0M_le : b₀ * M + M ≤ M * N + M + 1 := by
        have hb0_lt_N : b₀ < N := by
          have : 0 ≤ k * D := Nat.zero_le _
          omega
        have : b₀ * M ≤ N * M := Nat.mul_le_mul_right M (le_of_lt hb0_lt_N)
        nlinarith
      exact strongMonoAP_shift hAP_in_blk hb0M_le
    · -- Case 2: Block b₀ contains a color-focused m-fan with focus x₀ < M!
      obtain ⟨x₀, γ, d, hx₀_lt, hγ_inj, hd_spec, hfan_col⟩ := hfan
      let γ_new : Fin r := c (b₀ * M + x₀)
      by_cases hex : ∃ t : Fin m, γ t = γ_new
      · -- Subcase 2a: Focus color γ_new collides with some existing ray γ t ⇒ monochromatic (k+1)-AP!
        left
        obtain ⟨t, ht_eq⟩ := hex
        obtain ⟨hdt1, hdt_le⟩ := hd_spec t
        let a : ℕ := b₀ * M + (x₀ - k * d t)
        refine ⟨a, d t, γ t, hdt1, ?_, ?_⟩
        · -- Need a + (k + 1) * d t < M * N + M + 1
          have hb0_lt_N : b₀ < N := by omega
          have hdt_lt_M : d t ≤ x₀ := by
            calc d t = 1 * d t := (Nat.one_mul _).symm
              _ ≤ k * d t := Nat.mul_le_mul_right (d t) hk
              _ ≤ x₀ := hdt_le
          have h1 : a + (k + 1) * d t = b₀ * M + x₀ + d t := by
            have hmul : (k + 1) * d t = k * d t + d t := Nat.add_one_mul k (d t)
            dsimp only [a]; omega
          have h2 : b₀ * M + M ≤ M * N := by
            have : (b₀ + 1) * M ≤ N * M := Nat.mul_le_mul_right M hb0_lt_N
            nlinarith
          omega
        · intro j hj
          by_cases hjk : j = k
          · subst j
            have harg : a + k * d t = b₀ * M + x₀ := by dsimp only [a]; omega
            rw [harg]
            exact ht_eq.symm
          · have hj_lt : j < k := by omega
            have hidx : k - 1 - j < k := by omega
            have harg : a + j * d t = b₀ * M + (x₀ - (k - 1 - j + 1) * d t) := by
              dsimp only [a]
              have hmul : j * d t + (k - 1 - j + 1) * d t = k * d t := by
                have hadd : j + (k - 1 - j + 1) = k := by omega
                calc j * d t + (k - 1 - j + 1) * d t = (j + (k - 1 - j + 1)) * d t := (Nat.add_mul _ _ _).symm
                  _ = k * d t := by rw [hadd]
              omega
            rw [harg]
            exact hfan_col t (k - 1 - j) hidx
      · -- Subcase 2b: γ_new is FRESH! Build a color-focused (m + 1)-fan at focus X = (b₀ + k * D) * M + x₀!
        right
        push Not at hex
        let X : ℕ := (b₀ + k * D) * M + x₀
        let γ' : Fin (m + 1) → Fin r := Fin.snoc γ γ_new
        let d' : Fin (m + 1) → ℕ := Fin.snoc (fun t => D * M + d t) (D * M)
        have hX_lt : X < M * N + M + 1 := by
          have h1 : (b₀ + k * D + 1) * M ≤ N * M := Nat.mul_le_mul_right M hbD_lt
          dsimp only [X]
          nlinarith
        have hγ'_inj : Function.Injective γ' := by
          intro i₁ i₂ heq
          revert i₂ heq
          refine Fin.lastCases ?_ (fun i₁' => ?_) i₁
          · intro i₂ heq
            revert heq
            refine Fin.lastCases (fun _ => rfl) (fun i₂' h => ?_) i₂
            simp only [γ', Fin.snoc_last, Fin.snoc_castSucc] at h
            exact (hex i₂' h.symm).elim
          · intro i₂ heq
            revert heq
            refine Fin.lastCases (fun h => ?_) (fun i₂' h => ?_) i₂
            · simp only [γ', Fin.snoc_last, Fin.snoc_castSucc] at h
              exact (hex i₁' h).elim
            · simp only [γ', Fin.snoc_castSucc] at h
              exact congrArg Fin.castSucc (hγ_inj h)
        refine ⟨X, γ', d', hX_lt, hγ'_inj, ?_, ?_⟩
        · intro t
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · simp only [d', Fin.snoc_last]
            refine ⟨by nlinarith, ?_⟩
            dsimp only [X]
            nlinarith
          · simp only [d', Fin.snoc_castSucc]
            obtain ⟨hdt1, hdt_le⟩ := hd_spec t'
            refine ⟨by nlinarith, ?_⟩
            dsimp only [X]
            nlinarith
        · intro t j hj
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · simp only [γ', d', Fin.snoc_last]
            have hq : k - (j + 1) < k := by omega
            have harg : X - (j + 1) * (D * M) = (b₀ + (k - (j + 1)) * D) * M + x₀ := by
              dsimp only [X]
              have h1 : (j + 1) * (D * M) + (k - (j + 1)) * D * M = k * D * M := by
                have hadd : (j + 1) + (k - (j + 1)) = k := by omega
                calc (j + 1) * (D * M) + (k - (j + 1)) * D * M
                    = ((j + 1) + (k - (j + 1))) * (D * M) := by ring
                  _ = k * D * M := by rw [hadd]; ring
              have h2 : (b₀ + k * D) * M = b₀ * M + k * D * M := by ring
              have h3 : (b₀ + (k - (j + 1)) * D) * M = b₀ * M + (k - (j + 1)) * D * M := by ring
              omega
            rw [harg]
            exact hblk_same (k - (j + 1)) hq x₀ hx₀_lt
          · simp only [γ', d', Fin.snoc_castSucc]
            obtain ⟨_, hdt_le⟩ := hd_spec t'
            have hq : k - (j + 1) < k := by omega
            have hsub_lt : x₀ - (j + 1) * d t' < M := by omega
            have hj_le : (j + 1) * d t' ≤ x₀ := by
              calc (j + 1) * d t' ≤ k * d t' := Nat.mul_le_mul_right (d t') (by omega)
                _ ≤ x₀ := hdt_le
            have harg : X - (j + 1) * (D * M + d t') =
                (b₀ + (k - (j + 1)) * D) * M + (x₀ - (j + 1) * d t') := by
              dsimp only [X]
              have h1 : (j + 1) * (D * M) + (k - (j + 1)) * D * M = k * D * M := by
                have hadd : (j + 1) + (k - (j + 1)) = k := by omega
                calc (j + 1) * (D * M) + (k - (j + 1)) * D * M
                    = ((j + 1) + (k - (j + 1))) * (D * M) := by ring
                  _ = k * D * M := by rw [hadd]; ring
              have h2 : (j + 1) * (D * M + d t') = (j + 1) * (D * M) + (j + 1) * d t' := by ring
              have h3 : (b₀ + k * D) * M = b₀ * M + k * D * M := by ring
              have h4 : (b₀ + (k - (j + 1)) * D) * M = b₀ * M + (k - (j + 1)) * D * M := by ring
              omega
            rw [harg, hblk_same (k - (j + 1)) hq (x₀ - (j + 1) * d t') hsub_lt]
            exact hfan_col t' j hj

/-- **Strong Van der Waerden Theorem** (with `a + k * d < W`):
    Proved by induction on progression length `k ≥ 1` using `exists_color_focused_fan_or_ap`
    at `m = r + 1` (impossible by pigeonhole since `γ : Fin (r + 1) → Fin r` cannot be injective!). -/
theorem van_der_waerden_strong (k : ℕ) (hk : 1 ≤ k) :
    ∀ r : ℕ, 1 ≤ r → ∃ W : ℕ, ∀ c : ℕ → Fin r, HasStrongMonoAP c k W := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case k = 1: W = 2 (a = 0, d = 1 ⇒ a + 1 * 1 = 1 < 2!)
      intro r _
      refine ⟨2, fun c => ⟨0, 1, c 0, le_rfl, by omega, fun j hj => ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0; simp
    | succ k' =>
      intro r hr
      have hk1 : 1 ≤ k' + 1 := Nat.succ_pos k'
      obtain ⟨F, _, hF⟩ := exists_color_focused_fan_or_ap hk1 (ih hk1) hr (r + 1)
      refine ⟨F, fun c => ?_⟩
      rcases hF c with hAP | hfan
      · exact hAP
      · exfalso
        obtain ⟨_, γ, _, _, hγ_inj, _, _⟩ := hfan
        have hle := Fintype.card_le_of_injective γ hγ_inj
        simp only [Fintype.card_fin] at hle
        omega

/-- **Van der Waerden's Theorem (1927)** (proved 100% from scratch):
    For every number of colors `r ≥ 1` and progression length `k ≥ 1`, there exists `W : ℕ`
    such that EVERY `r`-coloring `c : ℕ → Fin r` contains a monochromatic `k`-term arithmetic
    progression `a, a + d, ..., a + (k - 1) * d` (`d ≥ 1`) inside `{0, ..., W - 1}`. -/
theorem van_der_waerden_theorem {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ W : ℕ, ∀ c : ℕ → Fin r, HasMonoAP c k W := by
  obtain ⟨W, hW⟩ := van_der_waerden_strong k hk r hr
  exact ⟨W, fun c => hasMonoAP_of_strong (hW c)⟩

/-- **Finite-Interval Form of Van der Waerden's Theorem**:
    Every `r`-coloring of `Fin W` contains a monochromatic `k`-term arithmetic progression. -/
theorem van_der_waerden_finite_interval {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ W : ℕ, ∀ c : Fin W → Fin r,
      ∃ (a d : ℕ) (γ : Fin r) (_ : 1 ≤ d) (hlt : a + (k - 1) * d < W),
        ∀ (j : ℕ) (hj : j < k), c ⟨a + j * d, by
          have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega⟩ = γ := by
  obtain ⟨W, hW⟩ := van_der_waerden_theorem hr hk
  refine ⟨W, fun c => ?_⟩
  let cExt : ℕ → Fin r := fun n => if h : n < W then c ⟨n, h⟩ else ⟨0, by omega⟩
  obtain ⟨a, d, γ, hd, hlt, hcol⟩ := hW cExt
  refine ⟨a, d, γ, hd, hlt, fun j hj => ?_⟩
  have hle : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
  have hbound : a + j * d < W := by omega
  have hc := hcol j hj
  dsimp only [cExt] at hc
  simpa [hbound] using hc

/-- **Infinite Van der Waerden Corollary**:
    In any finite coloring of `ℕ`, there exist monochromatic arithmetic progressions of every length `k ≥ 1`. -/
theorem van_der_waerden_infinite {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (a d : ℕ) (γ : Fin r), 1 ≤ d ∧ ∀ j < k, c (a + j * d) = γ := by
  obtain ⟨W, hW⟩ := van_der_waerden_theorem hr hk
  obtain ⟨a, d, γ, hd, _, hcol⟩ := hW c
  exact ⟨a, d, γ, hd, hcol⟩

/-! ### Exact Small Van der Waerden Number `W(2, 3) = 9` -/

/-- Explicit 2-coloring of `{0, ..., 7}` (`[0, 0, 1, 1, 0, 0, 1, 1]`) with NO monochromatic 3-AP,
    proving the sharp lower bound `W(2, 3) > 8`. -/
theorem vdw_two_three_lower :
    ∃ c : Fin 8 → Fin 2,
      ¬ ∃ (a d : ℕ) (γ : Fin 2) (_ : 1 ≤ d) (hlt : a + 2 * d < 8),
        c ⟨a, by omega⟩ = γ ∧ c ⟨a + d, by omega⟩ = γ ∧ c ⟨a + 2 * d, hlt⟩ = γ := by
  refine ⟨fun i => if i.1 ∈ ({0, 1, 4, 5} : Finset ℕ) then 0 else 1, ?_⟩
  rintro ⟨a, d, γ, hd, hlt, h0, h1, h2⟩
  have ha_lt : a < 8 := by omega
  have hd_lt : d < 4 := by omega
  interval_cases d <;> interval_cases a <;> (try omega) <;> fin_cases γ <;> simp_all

/-- **Exact Upper Bound `W(2, 3) ≤ 9`**:
    EVERY 2-coloring of `{0, ..., 8}` contains a monochromatic 3-term arithmetic progression!
    Together with `vdw_two_three_lower`, this establishes the exact value `W(2, 3) = 9`. -/
theorem vdw_two_three_exact (c : Fin 9 → Fin 2) :
    ∃ (a d : ℕ) (γ : Fin 2) (_ : 1 ≤ d) (hlt : a + 2 * d < 9),
      c ⟨a, by omega⟩ = γ ∧ c ⟨a + d, by omega⟩ = γ ∧ c ⟨a + 2 * d, hlt⟩ = γ := by
  -- Prove the WLOG c 4 = 0 core lemma first (symmetry flips 0 ↔ 1 via `1 - c i`)!
  have hcore : ∀ f : Fin 9 → Fin 2, f 4 = 0 →
      ∃ (a d : ℕ) (γ : Fin 2) (_ : 1 ≤ d) (hlt : a + 2 * d < 9),
        f ⟨a, by omega⟩ = γ ∧ f ⟨a + d, by omega⟩ = γ ∧ f ⟨a + 2 * d, hlt⟩ = γ := by
    intro f hf4
    by_contra hno
    have hforbid : ∀ (a d : ℕ) (hd : 1 ≤ d) (hlt : a + 2 * d < 9) (γ : Fin 2),
        f ⟨a, by omega⟩ = γ → f ⟨a + d, by omega⟩ = γ → f ⟨a + 2 * d, hlt⟩ = γ → False :=
      fun a d hd hlt γ h1 h2 h3 => hno ⟨a, d, γ, hd, hlt, h1, h2, h3⟩
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    have hneq1 : ∀ x : Fin 2, x ≠ 0 → x = 1 := fun x hx => (hfin2 x).resolve_left hx
    have hneq0 : ∀ x : Fin 2, x ≠ 1 → x = 0 := fun x hx => (hfin2 x).resolve_right hx
    -- Helper: if f 3 = 0 (with f 4 = 0), contradiction in 6 lines!
    have h3_not_0 : ∀ g : Fin 9 → Fin 2, g 4 = 0 → g 3 = 0 →
        (∀ (a d : ℕ) (hd : 1 ≤ d) (hlt : a + 2 * d < 9) (γ : Fin 2),
          g ⟨a, by omega⟩ = γ → g ⟨a + d, by omega⟩ = γ → g ⟨a + 2 * d, hlt⟩ = γ → False) →
        False := by
      intro g hg4 hg3 hfb
      have hg2 : g 2 = 1 := hneq1 _ fun h => hfb 2 1 (by omega) (by omega) 0 h hg3 hg4
      have hg5 : g 5 = 1 := hneq1 _ fun h => hfb 3 1 (by omega) (by omega) 0 hg3 hg4 h
      rcases hfin2 (g 6) with hg6 | hg6
      · have hg8 : g 8 = 1 := hneq1 _ fun h => hfb 4 2 (by omega) (by omega) 0 hg4 hg6 h
        exact hfb 2 3 (by omega) (by omega) 1 hg2 hg5 hg8
      · have hg7 : g 7 = 0 := hneq0 _ fun h => hfb 5 1 (by omega) (by omega) 1 hg5 hg6 h
        have hg1 : g 1 = 1 := hneq1 _ fun h => hfb 1 3 (by omega) (by omega) 0 h hg4 hg7
        have hg8 : g 8 = 0 := hneq0 _ fun h => hfb 2 3 (by omega) (by omega) 1 hg2 hg5 h
        have hg0 : g 0 = 0 := hneq0 _ fun h => hfb 0 1 (by omega) (by omega) 1 h hg1 hg2
        exact hfb 0 4 (by omega) (by omega) 0 hg0 hg4 hg8
    rcases hfin2 (f 3) with hf3 | hf3
    · exact h3_not_0 f hf4 hf3 hforbid
    · rcases hfin2 (f 5) with hf5 | hf5
      · -- Mirror symmetry g(i) = f(8 - i) swaps 3 and 5 while fixing 4!
        let g : Fin 9 → Fin 2 := fun i => f ⟨8 - i.1, by omega⟩
        have hg4 : g 4 = 0 := hf4
        have hg3 : g 3 = 0 := hf5
        refine h3_not_0 g hg4 hg3 fun a d hd hlt γ h1 h2 h3 => ?_
        refine hforbid (8 - (a + 2 * d)) d hd (by omega) γ ?_ ?_ ?_
        · exact h3
        · have heq : (⟨8 - (a + 2 * d) + d, by omega⟩ : Fin 9) = ⟨8 - (a + d), by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [heq]; exact h2
        · have heq : (⟨8 - (a + 2 * d) + 2 * d, by omega⟩ : Fin 9) = ⟨8 - a, by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [heq]; exact h1
      · -- Both f 3 = 1 and f 5 = 1 ⇒ f 1 = 0, f 7 = 0, so (1, 4, 7) is all 0!
        have hf1 : f 1 = 0 := hneq0 _ fun h => hforbid 1 2 (by omega) (by omega) 1 h hf3 hf5
        have hf7 : f 7 = 0 := hneq0 _ fun h => hforbid 3 2 (by omega) (by omega) 1 hf3 hf5 h
        exact hforbid 1 3 (by omega) (by omega) 0 hf1 hf4 hf7
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  rcases hfin2 (c 4) with hc4 | hc4
  · exact hcore c hc4
  · let cFlip : Fin 9 → Fin 2 := fun i => 1 - c i
    have hflip4 : cFlip 4 = 0 := by dsimp only [cFlip]; rw [hc4]; decide
    obtain ⟨a, d, γ, hd, hlt, h1, h2, h3⟩ := hcore cFlip hflip4
    have hinv : ∀ x y : Fin 2, 1 - x = y → x = 1 - y := fun x y h => by
      fin_cases x <;> fin_cases y <;> simp_all
    exact ⟨a, d, 1 - γ, hd, hlt, hinv _ _ h1, hinv _ _ h2, hinv _ _ h3⟩

end VanDerWaerden
