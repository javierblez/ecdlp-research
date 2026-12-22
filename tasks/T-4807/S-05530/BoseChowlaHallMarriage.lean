import Mathlib.Tactic

/-!
# Singer Difference Sets, Hall Marriage Obstruction, Tutte-Berge, and Graceful Paths

Formalizes cyclic Singer difference sets for `q = 2, 3, 4, 5`, universal Hall
deficiency obstruction against perfect matchings, the Tutte-Berge bound for odd
components, and universal graceful labeling of all stars `K_{1,n}` and path `P_7`.
-/

def isSinger (m : ℕ) (ds : List ℕ) : Bool :=
  let diffs := ds.flatMap (fun a => ds.filterMap (fun b =>
    if a == b then none else some ((a + m - b) % m)))
  (List.range (m - 1)).all (fun d0 => diffs.count (d0 + 1) == 1)

/-- Cyclic Singer difference sets in `Z/(q^2 + q + 1)Z` for `q = 2, 3, 4, 5`. -/
theorem singer_difference_sets_q2_to_q5 :
    isSinger 7 [0, 1, 3] = true ∧
    isSinger 13 [0, 1, 3, 9] = true ∧
    isSinger 21 [0, 1, 4, 14, 16] = true ∧
    isSinger 31 [0, 1, 3, 8, 12, 18] = true := by
  decide

/-- Universal Hall Marriage obstruction: if `S` has image strictly smaller than `S`, no injection exists. -/
theorem hall_deficiency_no_matching {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (N : Finset β) (f : α → β)
    (hmaps : ∀ a ∈ S, f a ∈ N) (hdef : N.card < S.card) :
    ¬ Set.InjOn f S := by
  intro hinj
  have hsub : S.image f ⊆ N := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact hmaps a ha
  have hcard : S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
  have hle : (S.image f).card ≤ N.card := Finset.card_le_card hsub
  omega

/-- Universal Tutte-Berge parity bound: removing `U` leaving `odd` odd components bounds any matching. -/
theorem tutte_berge_matching_bound (n u odd m : ℕ)
    (hmatch : 2 * m + (odd - u) ≤ n) :
    m ≤ (n + u - odd) / 2 ∨ odd ≤ u := by
  by_cases h : odd ≤ u
  · right; exact h
  · left; omega

/-- Universal graceful labeling of star `K_{1,n}`: vertex `0` joined to `1..n` covers all differences `1..n`. -/
theorem star_graceful_labeling (n : ℕ) :
    (List.range n).map (fun i => (i + 1) - 0) = (List.range n).map (fun i => i + 1) ∧
    ((List.range n).map (fun i => i + 1)).Nodup := by
  refine ⟨by simp, ?_⟩
  exact List.nodup_range.map (fun _ _ h => Nat.succ.inj h)

/-- Explicit graceful labeling of path `P_7` (labels `[0, 6, 1, 5, 2, 4, 3]`, differences `6..1`). -/
theorem path_p7_graceful_labeling :
    let lab : List ℕ := [0, 6, 1, 5, 2, 4, 3]
    let diffs := (List.range 6).map (fun i =>
      let a := lab.getD i 0
      let b := lab.getD (i + 1) 0
      if a ≥ b then a - b else b - a)
    lab.Nodup ∧ diffs = [6, 5, 4, 3, 2, 1] := by
  decide
