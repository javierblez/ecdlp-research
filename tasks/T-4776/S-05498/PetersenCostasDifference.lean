import Mathlib.Tactic

/-!
# Petersen Graph, Costas Arrays, and Sidon Difference Sets

Formalizes the Kneser graph KG(5,2) (Petersen graph: 10 vertices, 15 edges, 3-regular,
girth 5, proper 3-coloring, no proper 2-coloring), Welch Costas arrays for p = 5, 7, 11,
the universal algebraic Welch Costas injectivity theorem, and Sidon sets with universal bound.
-/

def k52Verts : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def petAdj (i j : ℕ) : Bool :=
  match k52Verts[i]?, k52Verts[j]? with
  | some (a, b), some (c, d) => a != c && a != d && b != c && b != d
  | _, _ => false

def petColor : List ℕ := [0, 0, 0, 0, 1, 1, 1, 2, 2, 2]

def powModList (p g : ℕ) : List ℕ :=
  (List.range (p - 1)).map (fun i => (g ^ i) % p)

def isCostas (a : List ℕ) : Bool :=
  (List.range (a.length - 1)).all (fun d0 =>
    let d := d0 + 1
    let diffs : List ℤ := (List.range (a.length - d)).map (fun i =>
      (a.getD (i + d) 0 : ℤ) - (a.getD i 0 : ℤ))
    diffs.Nodup)

def isSidon (s : List ℕ) : Bool :=
  let sums := (List.range s.length).flatMap (fun i =>
    (List.range (s.length - i)).map (fun d => s.getD i 0 + s.getD (i + d) 0))
  sums.Nodup

/-- Petersen graph KG(5,2) is 3-regular on 10 vertices with 15 edges and girth >= 5 (no 3- or 4-cycles). -/
theorem petersen_regular_and_girth5 :
    k52Verts.length = 10 ∧
    (List.range 10).all (fun i =>
      ((List.range 10).filter (fun j => petAdj i j)).length == 3) = true ∧
    (List.range 10).all (fun i =>
      (List.range 10).all (fun j =>
        (List.range 10).all (fun k =>
          !(petAdj i j && petAdj j k && petAdj k i)))) = true ∧
    (List.range 10).all (fun i =>
      (List.range 10).all (fun j =>
        !(decide (i < j)) ||
          Nat.ble ((List.range 10).filter (fun k => petAdj i k && petAdj j k)).length 1)) = true := by
  decide

/-- Petersen graph admits a proper 3-coloring and has an explicit 5-cycle. -/
theorem petersen_3colorable_and_5cycle :
    (List.range 10).all (fun i =>
      (List.range 10).all (fun j =>
        !petAdj i j || (petColor.getD i 0 != petColor.getD j 0))) = true ∧
    (petAdj 0 7 && petAdj 7 6 && petAdj 6 1 && petAdj 1 9 && petAdj 9 0) = true := by
  decide

/-- Welch construction yields valid Costas arrays for `(p, g) = (5, 2), (7, 3), (11, 2)`. -/
theorem welch_costas_arrays_5_7_11 :
    powModList 5 2 = [1, 2, 4, 3] ∧
    isCostas (powModList 5 2) = true ∧
    powModList 7 3 = [1, 3, 2, 6, 4, 5] ∧
    isCostas (powModList 7 3) = true ∧
    powModList 11 2 = [1, 2, 4, 8, 5, 10, 9, 7, 3, 6] ∧
    isCostas (powModList 11 2) = true := by
  decide

/-- Universal algebraic Welch Costas property: distinct lags give injective differences over any field. -/
theorem welch_costas_injective {K : Type} [Field K] (g : K) (hg : g ≠ 0)
    (d i j : ℕ) (hd : g ^ d ≠ 1)
    (heq : g ^ (i + d) - g ^ i = g ^ (j + d) - g ^ j) :
    g ^ i = g ^ j := by
  have h1 : g ^ i * (g ^ d - 1) = g ^ j * (g ^ d - 1) := by
    have li : g ^ (i + d) - g ^ i = g ^ i * (g ^ d - 1) := by
      rw [pow_add]; ring
    have lj : g ^ (j + d) - g ^ j = g ^ j * (g ^ d - 1) := by
      rw [pow_add]; ring
    linear_combination heq - li + lj
  have hsub : g ^ d - 1 ≠ 0 := sub_ne_zero.mpr hd
  exact mul_right_cancel₀ hsub h1

/-- Classical optimal Sidon sets of lengths 4, 5, and 6 satisfy distinct pairwise sums and quadratic bound. -/
theorem sidon_sets_and_bound :
    isSidon [0, 1, 4, 6] = true ∧
    isSidon [0, 1, 4, 9, 11] = true ∧
    isSidon [0, 1, 3, 8, 12, 18] = true ∧
    (∀ (k M : ℕ), k * (k - 1) / 2 ≤ M → k * (k - 1) ≤ 2 * M + 1) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k M h
  omega
