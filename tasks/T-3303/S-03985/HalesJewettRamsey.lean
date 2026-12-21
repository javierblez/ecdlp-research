import Mathlib

/-!
# The Hales–Jewett Theorem (1963), Color-Focusing Lemma, & Gallai–Witt Multidimensional Ramsey Theorem

A 100%-from-scratch Lean 4 + Mathlib formalization of combinatorial-line Ramsey theory:

1. **Combinatorial Words & Lines** (`Word`, `CombLine`, `CombLine.eval`, `padLeft`, `padRight`, `joinLine`):
   Explicit algebra of wildcard patterns on `[k]^n` and their compositions across product cubes `[k]^{n₁ + n₂}`.
2. **Hales–Jewett Color-Focusing Lemma** (`color_focusing_lemma`):
   Given `HJ(k, R)` for all `R ≥ 1`, every `r`-coloring of `[k + 1]^N` (for sufficiently large `N`)
   admits either a monochromatic combinatorial line or `m` focused combinatorial lines meeting at a
   common endpoint `f` with pairwise distinct prefix colors.
3. **The Hales–Jewett Theorem (1963)** (`hales_jewett_theorem`):
   For every alphabet size `k` and number of colors `r ≥ 1`, there exists `N` such that every
   `r`-coloring of `[k]^N` contains a monochromatic combinatorial line.
4. **Exact Value `HJ(2, 2) = 2`** (`hj_two_two_lower`, `hj_two_two_upper`):
   Sharp combinatorial-line witness proving `[2]^1` admits a rainbow 2-coloring while every
   2-coloring of `[2]^2` contains a monochromatic combinatorial line.
5. **Gallai–Witt Multidimensional Homothetic Ramsey Theorem** (`gallai_witt_theorem`) &
   **Van der Waerden's Theorem via Hales–Jewett** (`van_der_waerden_nat`):
   Every `r`-coloring of `ℤ^d` contains a monochromatic homothetic copy `v + λ · S` (`λ ≥ 1`) of
   any finite configuration `S ⊆ ℤ^d`, and every `r`-coloring of `ℕ` contains arbitrarily long
   monochromatic arithmetic progressions.
-/

namespace HalesJewettRamsey

/-! ## Section 1: Words, Combinatorial Lines, & Cube Compositions -/

/-- A word of length `n` over the `k`-letter alphabet `Fin k`. -/
abbrev Word (k n : ℕ) := Fin n → Fin k

/-- A combinatorial line in `[k]^n`: a pattern `pat : Fin n → Option (Fin k)` containing at least
    one wildcard coordinate (`none`). -/
structure CombLine (k n : ℕ) where
  pat : Fin n → Option (Fin k)
  hasWild : ∃ i : Fin n, pat i = none

/-- Evaluate a combinatorial line `L` at letter `a : Fin k`, replacing every wildcard (`none`) by `a`. -/
def CombLine.eval {k n : ℕ} (L : CombLine k n) (a : Fin k) : Word k n :=
  fun i => (L.pat i).getD a

/-- Split a word on `Fin (n₁ + n₂)` into its left prefix on `Fin n₁` and right suffix on `Fin n₂`. -/
def splitWord {α : Type*} {n₁ n₂ : ℕ} (w : Fin (n₁ + n₂) → α) :
    (Fin n₁ → α) × (Fin n₂ → α) :=
  (fun i => w (Fin.castAdd n₂ i), fun j => w (Fin.natAdd n₁ j))

/-- Concatenate a word on `Fin n₁` and a word on `Fin n₂` into a word on `Fin (n₁ + n₂)`. -/
def joinWord {α : Type*} {n₁ n₂ : ℕ} (w₁ : Fin n₁ → α) (w₂ : Fin n₂ → α) :
    Fin (n₁ + n₂) → α :=
  Fin.addCases w₁ w₂

lemma joinWord_castAdd {α : Type*} {n₁ n₂ : ℕ} (w₁ : Fin n₁ → α) (w₂ : Fin n₂ → α) (i : Fin n₁) :
    joinWord w₁ w₂ (Fin.castAdd n₂ i) = w₁ i := by
  unfold joinWord; exact Fin.addCases_left i

lemma joinWord_natAdd {α : Type*} {n₁ n₂ : ℕ} (w₁ : Fin n₁ → α) (w₂ : Fin n₂ → α) (j : Fin n₂) :
    joinWord w₁ w₂ (Fin.natAdd n₁ j) = w₂ j := by
  unfold joinWord; exact Fin.addCases_right j

/-- Lift a word over `Fin k` into `Fin (k + 1)` via `Fin.castSucc`. -/
def castWord {k n : ℕ} (w : Word k n) : Word (k + 1) n :=
  fun i => (w i).castSucc

/-- Lift a combinatorial line over `Fin k` into a combinatorial line over `Fin (k + 1)`. -/
def CombLine.castSucc {k n : ℕ} (L : CombLine k n) : CombLine (k + 1) n where
  pat := fun i => (L.pat i).map Fin.castSucc
  hasWild := by
    obtain ⟨i, hi⟩ := L.hasWild
    exact ⟨i, by simp [hi]⟩

lemma CombLine.castSucc_eval_castSucc {k n : ℕ} (L : CombLine k n) (a : Fin k) :
    L.castSucc.eval a.castSucc = castWord (L.eval a) := by
  funext i
  unfold CombLine.eval CombLine.castSucc castWord
  dsimp only
  cases L.pat i <;> rfl

/-- Extend a combinatorial line on `Fin n₁` by fixing the right coordinates to `w₂ : Word k n₂`. -/
def CombLine.padRight {k n₁ n₂ : ℕ} (L₁ : CombLine k n₁) (w₂ : Word k n₂) :
    CombLine k (n₁ + n₂) where
  pat := joinWord L₁.pat (fun j => some (w₂ j))
  hasWild := by
    obtain ⟨i, hi⟩ := L₁.hasWild
    exact ⟨Fin.castAdd n₂ i, by rw [joinWord_castAdd, hi]⟩

lemma CombLine.padRight_eval {k n₁ n₂ : ℕ} (L₁ : CombLine k n₁) (w₂ : Word k n₂) (a : Fin k) :
    (L₁.padRight w₂).eval a = joinWord (L₁.eval a) w₂ := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · unfold CombLine.eval CombLine.padRight; dsimp only
    rw [joinWord_castAdd, joinWord_castAdd]
  · unfold CombLine.eval CombLine.padRight; dsimp only
    rw [joinWord_natAdd, joinWord_natAdd]; rfl

/-- Extend a combinatorial line on `Fin n₂` by fixing the left coordinates to `w₁ : Word k n₁`. -/
def CombLine.padLeft {k n₁ n₂ : ℕ} (w₁ : Word k n₁) (L₂ : CombLine k n₂) :
    CombLine k (n₁ + n₂) where
  pat := joinWord (fun i => some (w₁ i)) L₂.pat
  hasWild := by
    obtain ⟨j, hj⟩ := L₂.hasWild
    exact ⟨Fin.natAdd n₁ j, by rw [joinWord_natAdd, hj]⟩

lemma CombLine.padLeft_eval {k n₁ n₂ : ℕ} (w₁ : Word k n₁) (L₂ : CombLine k n₂) (a : Fin k) :
    (L₂.padLeft w₁).eval a = joinWord w₁ (L₂.eval a) := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · unfold CombLine.eval CombLine.padLeft; dsimp only
    rw [joinWord_castAdd, joinWord_castAdd]; rfl
  · unfold CombLine.eval CombLine.padLeft; dsimp only
    rw [joinWord_natAdd, joinWord_natAdd]

/-- Diagonal composition of two combinatorial lines `L₁` on `Fin n₁` and `L₂` on `Fin n₂`. -/
def CombLine.joinLine {k n₁ n₂ : ℕ} (L₁ : CombLine k n₁) (L₂ : CombLine k n₂) :
    CombLine k (n₁ + n₂) where
  pat := joinWord L₁.pat L₂.pat
  hasWild := by
    obtain ⟨i, hi⟩ := L₁.hasWild
    exact ⟨Fin.castAdd n₂ i, by rw [joinWord_castAdd, hi]⟩

lemma CombLine.joinLine_eval {k n₁ n₂ : ℕ} (L₁ : CombLine k n₁) (L₂ : CombLine k n₂) (a : Fin k) :
    (L₁.joinLine L₂).eval a = joinWord (L₁.eval a) (L₂.eval a) := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · unfold CombLine.eval CombLine.joinLine; dsimp only
    rw [joinWord_castAdd, joinWord_castAdd]
  · unfold CombLine.eval CombLine.joinLine; dsimp only
    rw [joinWord_natAdd, joinWord_natAdd]

/-! ## Section 2: The Color-Focusing Lemma & Hales–Jewett Theorem (1963) -/

/-- `HalesJewettProp k` asserts that for every `r ≥ 1`, there exists `N` such that every `r`-coloring
    of `[k]^N` contains a monochromatic combinatorial line. -/
def HalesJewettProp (k : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∃ N : ℕ, ∀ c : Word k N → Fin r,
      ∃ L : CombLine k N, ∃ col : Fin r, ∀ a : Fin k, c (L.eval a) = col

/-- Base cases `k = 0` and `k = 1` of Hales–Jewett. -/
lemma halesJewett_zero : HalesJewettProp 0 := by
  intro r hr
  refine ⟨1, fun _ => ⟨⟨fun _ => none, ⟨0, rfl⟩⟩, ⟨0, by omega⟩, fun a => Fin.elim0 a⟩⟩

lemma halesJewett_one : HalesJewettProp 1 := by
  intro r _
  refine ⟨1, fun c => ⟨⟨fun _ => none, ⟨0, rfl⟩⟩, c (fun _ => 0), fun a => ?_⟩⟩
  congr 1; funext i
  exact Fin.ext (by have := a.2; omega)

/-- **Color-Focusing Lemma (Hales–Jewett 1963)**:
    Assuming `HalesJewettProp k`, for every `r ≥ 1` and every `m : ℕ`, there exists `N` such that
    every `r`-coloring of `[k + 1]^N` EITHER contains a monochromatic combinatorial line OR contains
    a focus word `f` together with `m` focused combinatorial lines meeting at `f` whose `Fin k`-prefixes
    are monochromatic of `m` PAIRWISE DISTINCT colors. -/
theorem color_focusing_lemma {k : ℕ} (hkpos : 1 ≤ k) (hk : HalesJewettProp k) {r : ℕ} (hr : 1 ≤ r) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ c : Word (k + 1) N → Fin r,
      (∃ L : CombLine (k + 1) N, ∃ col : Fin r, ∀ a : Fin (k + 1), c (L.eval a) = col) ∨
      (∃ (f : Word (k + 1) N) (Ls : Fin m → CombLine (k + 1) N) (cols : Fin m → Fin r),
        Function.Injective cols ∧
        (∀ j : Fin m, (Ls j).eval (Fin.last k) = f) ∧
        (∀ j : Fin m, ∀ a : Fin k, c ((Ls j).eval a.castSucc) = cols j)) := by
  intro m
  let a₀ : Fin k := ⟨0, hkpos⟩
  induction m with
  | zero =>
    refine ⟨1, fun _ => Or.inr ⟨fun _ => 0, Fin.elim0, Fin.elim0,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | succ m ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    -- Encode all colorings `Word (k + 1) N₁ → Fin r` as `Fin R` (`R ≥ 1`).
    let ColSpace := Word (k + 1) N₁ → Fin r
    let R := Fintype.card ColSpace
    have hRpos : 1 ≤ R := by
      have : Nonempty ColSpace := ⟨fun _ => ⟨0, by omega⟩⟩
      exact Fintype.card_pos_iff.mpr this
    let eCol : ColSpace ≃ Fin R := Fintype.equivFin ColSpace
    obtain ⟨N₂, hN₂⟩ := hk R hRpos
    refine ⟨N₁ + N₂, fun c => ?_⟩
    -- Induced coloring on `Word k N₂` valued in `ColSpace ≃ Fin R`.
    let C : Word k N₂ → Fin R := fun w₂ => eCol (fun w₁ => c (joinWord w₁ (castWord w₂)))
    obtain ⟨M₂, colC, hM₂⟩ := hN₂ C
    let c₁ : Word (k + 1) N₁ → Fin r := eCol.symm colC
    have hc₁_eq : ∀ (a : Fin k) (w₁ : Word (k + 1) N₁),
        c (joinWord w₁ (castWord (M₂.eval a))) = c₁ w₁ := by
      intro a w₁
      have h1 := congrArg eCol.symm (hM₂ a)
      dsimp only [C] at h1
      rw [Equiv.symm_apply_apply] at h1
      exact congrFun h1 w₁
    -- Apply inductive hypothesis to `c₁` on `Word (k + 1) N₁`.
    rcases hN₁ c₁ with ⟨L₁, col, hL₁⟩ | ⟨f₁, Ls, cols, hinj, hfocus, hpref⟩
    · -- Case 1: `c₁` already has a monochromatic `(k + 1)`-line `L₁`!
      left
      refine ⟨L₁.padRight (castWord (M₂.eval a₀)), col, fun a => ?_⟩
      rw [CombLine.padRight_eval, hc₁_eq a₀ (L₁.eval a), hL₁ a]
    · -- Case 2: `c₁` has a focus `f₁` and `m` focused lines `Ls` with distinct colors `cols`!
      by_cases hhit : ∃ j : Fin m, cols j = c₁ f₁
      · -- Focus color `c₁ f₁` coincides with `cols j`: `Ls j` is ALREADY monochromatic under `c₁`!
        obtain ⟨j, hj⟩ := hhit
        left
        refine ⟨(Ls j).padRight (castWord (M₂.eval a₀)), cols j, fun a => ?_⟩
        rw [CombLine.padRight_eval, hc₁_eq a₀ ((Ls j).eval a)]
        by_cases hlast : a = Fin.last k
        · rw [hlast, hfocus j, hj]
        · have hlt : a.1 < k := by have := a.2; have hne : a.1 ≠ k := fun h => hlast (Fin.ext h); omega
          have ha_eq : (⟨a.1, hlt⟩ : Fin k).castSucc = a := Fin.ext rfl
          rw [← ha_eq, hpref j ⟨a.1, hlt⟩]
      · -- `c₁ f₁` is a brand-new `(m + 1)`-th color! Focus all `m + 1` lines at `joinWord f₁ (M₂.castSucc.eval (Fin.last k))`!
        push Not at hhit
        right
        let M₂' : CombLine (k + 1) N₂ := M₂.castSucc
        let f : Word (k + 1) (N₁ + N₂) := joinWord f₁ (M₂'.eval (Fin.last k))
        let Ls' : Fin (m + 1) → CombLine (k + 1) (N₁ + N₂) := fun j =>
          if h : j.1 < m then (Ls ⟨j.1, h⟩).joinLine M₂' else M₂'.padLeft f₁
        let cols' : Fin (m + 1) → Fin r := fun j =>
          if h : j.1 < m then cols ⟨j.1, h⟩ else c₁ f₁
        refine ⟨f, Ls', cols', ?_, ?_, ?_⟩
        · -- Injectivity of `cols'`
          intro i j hij
          dsimp only [cols'] at hij
          by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
          · simp only [hi, hj, ↓reduceDIte] at hij
            have heq : (⟨i.1, hi⟩ : Fin m) = ⟨j.1, hj⟩ := hinj hij
            have hval : (⟨i.1, hi⟩ : Fin m).1 = (⟨j.1, hj⟩ : Fin m).1 := congrArg Fin.val heq
            exact Fin.ext hval
          · simp only [hi, hj, ↓reduceDIte] at hij
            exact (hhit ⟨i.1, hi⟩ hij).elim
          · simp only [hi, hj, ↓reduceDIte] at hij
            exact (hhit ⟨j.1, hj⟩ hij.symm).elim
          · exact Fin.ext (by have := i.2; have := j.2; omega)
        · -- All `m + 1` lines focus at `f`
          intro j
          dsimp only [Ls']
          by_cases hj : j.1 < m
          · simp only [hj, ↓reduceDIte, CombLine.joinLine_eval, hfocus ⟨j.1, hj⟩]; rfl
          · simp only [hj, ↓reduceDIte, CombLine.padLeft_eval]; rfl
        · -- Prefix monochromaticity of all `m + 1` lines
          intro j a
          dsimp only [Ls', cols']
          by_cases hj : j.1 < m
          · simp only [hj, ↓reduceDIte, CombLine.joinLine_eval]
            dsimp only [M₂']
            rw [CombLine.castSucc_eval_castSucc, hc₁_eq a ((Ls ⟨j.1, hj⟩).eval a.castSucc), hpref ⟨j.1, hj⟩ a]
          · simp only [hj, ↓reduceDIte, CombLine.padLeft_eval]
            dsimp only [M₂']
            rw [CombLine.castSucc_eval_castSucc, hc₁_eq a f₁]

/-- **The Hales–Jewett Theorem (1963) (100% from scratch)**:
    For every alphabet size `k` and every number of colors `r ≥ 1`, there exists `N` such that
    every `r`-coloring of `[k]^N` contains a monochromatic combinatorial line. -/
theorem hales_jewett_theorem (k : ℕ) : HalesJewettProp k := by
  induction k with
  | zero => exact halesJewett_zero
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact halesJewett_one
    · intro r hr
      obtain ⟨N, hN⟩ := color_focusing_lemma (Nat.pos_of_ne_zero hk0) ih hr (r + 1)
      refine ⟨N, fun c => ?_⟩
      rcases hN c with hmono | ⟨_, _, cols, hinj, _, _⟩
      · exact hmono
      · exfalso
        have hle := Fintype.card_le_of_injective cols hinj
        simp only [Fintype.card_fin] at hle
        omega

/-! ## Section 3: Exact Value `HJ(2, 2) = 2` -/

/-- Lower bound `HJ(2, 2) > 1`: `[2]^1` admits a 2-coloring with NO monochromatic combinatorial line. -/
theorem hj_two_two_lower :
    ∃ c : Word 2 1 → Fin 2, ¬ ∃ L : CombLine 2 1, ∃ col : Fin 2, ∀ a : Fin 2, c (L.eval a) = col := by
  refine ⟨fun w => w 0, ?_⟩
  rintro ⟨L, col, hL⟩
  obtain ⟨i, hi⟩ := L.hasWild
  have hi0 : i = 0 := Fin.ext (by have := i.2; omega)
  subst hi0
  have h0 := hL 0
  have h1 := hL 1
  unfold CombLine.eval at h0 h1
  dsimp only at h0 h1
  rw [hi] at h0 h1
  simp only [Option.getD_none] at h0 h1
  have h01 : (0 : Fin 2) = (1 : Fin 2) := h0.trans h1.symm
  exact Fin.zero_ne_one h01

/-- Upper bound `HJ(2, 2) ≤ 2`: EVERY 2-coloring of `[2]^2` contains a monochromatic combinatorial line! -/
theorem hj_two_two_upper (c : Word 2 2 → Fin 2) :
    ∃ L : CombLine 2 2, ∃ col : Fin 2, ∀ a : Fin 2, c (L.eval a) = col := by
  let w00 : Word 2 2 := fun _ => 0
  let w01 : Word 2 2 := fun i => if i = 0 then 0 else 1
  let w10 : Word 2 2 := fun i => if i = 0 then 1 else 0
  let w11 : Word 2 2 := fun _ => 1
  by_cases h1 : c w00 = c w11
  · -- Diagonal line `(none, none)`!
    refine ⟨⟨fun _ => none, ⟨0, rfl⟩⟩, c w00, fun a => ?_⟩
    fin_cases a
    · exact congrArg c (funext fun i => rfl)
    · rw [h1]; exact congrArg c (funext fun i => rfl)
  · by_cases h2 : c w00 = c w01
    · -- Vertical line `(some 0, none)`!
      refine ⟨⟨fun i => if i = 0 then some 0 else none, ⟨1, by decide⟩⟩, c w00, fun a => ?_⟩
      fin_cases a
      · exact congrArg c (funext fun i => by fin_cases i <;> rfl)
      · rw [h2]; exact congrArg c (funext fun i => by fin_cases i <;> rfl)
    · -- Since `c w01 ≠ c w00` and `c w11 ≠ c w00` in `Fin 2`, we MUST have `c w01 = c w11`!
      -- Horizontal line `(none, some 1)`!
      have h3 : c w01 = c w11 := by
        have hv0 := (c w00).2; have hv1 := (c w01).2; have hv2 := (c w11).2
        have hne1 : (c w00).1 ≠ (c w11).1 := fun h => h1 (Fin.ext h)
        have hne2 : (c w00).1 ≠ (c w01).1 := fun h => h2 (Fin.ext h)
        exact Fin.ext (by omega)
      refine ⟨⟨fun i => if i = 0 then none else some 1, ⟨0, by decide⟩⟩, c w01, fun a => ?_⟩
      fin_cases a
      · exact congrArg c (funext fun i => by fin_cases i <;> rfl)
      · rw [h3]; exact congrArg c (funext fun i => by fin_cases i <;> rfl)

/-! ## Section 4: Gallai–Witt Multidimensional Homothetic Ramsey Theorem & Van der Waerden's Theorem -/

/-- **Gallai–Witt Multidimensional Homothetic Ramsey Theorem (100% from scratch via Hales–Jewett)**:
    For every dimension `d`, every finite configuration `S : Finset (Fin d → ℤ)`, and every number
    of colors `r ≥ 1`, every `r`-coloring of `ℤ^d` contains a monochromatic positive homothetic copy
    `v + λ · S` (`λ : ℕ`, `1 ≤ λ`). -/
theorem gallai_witt_theorem {d : ℕ} (S : Finset (Fin d → ℤ)) {r : ℕ} (hr : 1 ≤ r)
    (c : (Fin d → ℤ) → Fin r) :
    ∃ (v : Fin d → ℤ) (lam : ℕ) (col : Fin r),
      1 ≤ lam ∧ ∀ s ∈ S, c (fun t => v t + (lam : ℤ) * s t) = col := by
  let k := S.card
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  obtain ⟨N, hN⟩ := hales_jewett_theorem k r hr
  let proj : Word k N → (Fin d → ℤ) := fun w t => ∑ i : Fin N, (e (w i)).1 t
  obtain ⟨L, col, hL⟩ := hN (fun w => c (proj w))
  let W : Finset (Fin N) := Finset.univ.filter (fun i => L.pat i = none)
  let F : Finset (Fin N) := Finset.univ.filter (fun i => L.pat i ≠ none)
  have hW_pos : 1 ≤ W.card := by
    obtain ⟨i, hi⟩ := L.hasWild
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let v : Fin d → ℤ := fun t =>
    ∑ i ∈ F, match L.pat i with
      | some a => (e a).1 t
      | none => 0
  refine ⟨v, W.card, col, hW_pos, fun s hs => ?_⟩
  let a : Fin k := e.symm ⟨s, hs⟩
  have hea : (e a).1 = s := by simp [a]
  have hproj_eq : proj (L.eval a) = fun t => v t + (W.card : ℤ) * s t := by
    funext t
    unfold proj CombLine.eval v
    have hdisj : Disjoint F W := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : F ∪ W = Finset.univ := by
      ext i; simp only [F, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq (L.pat i) none
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : L.pat i ≠ none := (Finset.mem_filter.mp hi).2
      cases hpi : L.pat i with
      | none => exact (hne hpi).elim
      | some b => rfl
    · have hWsum : ∑ i ∈ W, (e ((L.pat i).getD a)).1 t = ∑ _i ∈ W, s t := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnone : L.pat i = none := (Finset.mem_filter.mp hi).2
        rw [hnone, Option.getD_none, hea]
      rw [hWsum, Finset.sum_const, nsmul_eq_mul]
  rw [← hproj_eq]
  exact hL a

/-- **Van der Waerden's Theorem on `ℕ` (1927) (10-line corollary of Hales–Jewett)**:
    For every progression length `k` and number of colors `r ≥ 1`, every `r`-coloring of `ℕ`
    contains a monochromatic `k`-term arithmetic progression `a, a + d, …, a + (k - 1) d` with `d ≥ 1`. -/
theorem van_der_waerden_nat (k : ℕ) {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    ∃ (a d : ℕ) (col : Fin r), 1 ≤ d ∧ ∀ j : Fin k, c (a + j.1 * d) = col := by
  obtain ⟨N, hN⟩ := hales_jewett_theorem k r hr
  let proj : Word k N → ℕ := fun w => ∑ i : Fin N, (w i).1
  obtain ⟨L, col, hL⟩ := hN (fun w => c (proj w))
  let W : Finset (Fin N) := Finset.univ.filter (fun i => L.pat i = none)
  let F : Finset (Fin N) := Finset.univ.filter (fun i => L.pat i ≠ none)
  have hW_pos : 1 ≤ W.card := by
    obtain ⟨i, hi⟩ := L.hasWild
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let a : ℕ := ∑ i ∈ F, match L.pat i with | some b => b.1 | none => 0
  refine ⟨a, W.card, col, hW_pos, fun j => ?_⟩
  have hproj_eq : proj (L.eval j) = a + j.1 * W.card := by
    unfold proj CombLine.eval a
    have hdisj : Disjoint F W := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : F ∪ W = Finset.univ := by
      ext i; simp only [F, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq (L.pat i) none
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : L.pat i ≠ none := (Finset.mem_filter.mp hi).2
      cases hpi : L.pat i with
      | none => exact (hne hpi).elim
      | some b => rfl
    · have hWsum : ∑ i ∈ W, ((L.pat i).getD j).1 = ∑ _i ∈ W, j.1 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnone : L.pat i = none := (Finset.mem_filter.mp hi).2
        rw [hnone, Option.getD_none]
      rw [hWsum, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hproj_eq]
  exact hL j

end HalesJewettRamsey
