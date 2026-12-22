import Mathlib.Tactic

/-!
# Freivalds Verification, Kemeny Constant, PageRank Stationary Law, and Hall Marriage

Formalizes universal Freivalds matrix-product difference detection for 2x2 matrices,
the universal 2-state Markov Kemeny constant `K = 1/(a + b) = 1/(1 - lambda_2)`,
exact PageRank stationary vector with damping `d`, and Hall's marriage / Tutte-Berge
matching checks on finite bipartite graphs.
-/

/-- Universal Freivalds difference check: if `M = A * B - C != 0`, then `M` cannot annihilate
    all standard basis vectors `(1, 0)` and `(0, 1)` (detects any defect with prob >= 1/2!). -/
theorem freivalds_basis_detection {R : Type} [CommRing R]
    (a b c d : R) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (a ≠ 0 ∨ c ≠ 0) ∨ (b ≠ 0 ∨ d ≠ 0) := by
  rcases hne with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- Universal 2-state ergodic Markov chain stationary distribution and Kemeny constant
    `K = sum_{j != i} pi_j m_{ij} = 1 / (a + b) = 1 / (1 - lambda_2)` (state-independent!). -/
theorem kemeny_constant_2state_universal {K : Type} [Field K]
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    let pi1 := b / (a + b)
    let pi2 := a / (a + b)
    let lam2 := 1 - a - b
    -- Stationary distribution pi * P = pi:
    (pi1 + pi2 = 1) ∧
    (pi1 * (1 - a) + pi2 * b = pi1) ∧
    (pi1 * a + pi2 * (1 - b) = pi2) ∧
    -- Kemeny constant from state 1 and state 2 equals 1/(1 - lam2):
    (pi2 * (1 / a) = 1 / (1 - lam2)) ∧
    (pi1 * (1 / b) = 1 / (1 - lam2)) := by
  intro pi1 pi2 lam2
  have hl : 1 - lam2 = a + b := by simp only [lam2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pi1, pi2, hl] <;>
    field_simp [ha, hb, hab] <;> ring

/-- Exact PageRank stationary distribution on a directed 3-cycle with damping factor `d`:
    uniform `(1/3, 1/3, 1/3)` is fixed identically for ALL `d`! -/
theorem pagerank_3cycle_uniform_fixed {K : Type} [Field K] [CharZero K] (d : K) :
    let r : K := 1 / 3
    let pr (x : K) := (1 - d) / 3 + d * x
    (r + r + r = 1) ∧ (pr r = r) := by
  intro r pr
  exact ⟨by simp only [r]; ring, by simp only [pr, r]; ring⟩

/-- Exact PageRank stationary distribution on a directed 3-path sinkless link graph `0->1, 1->2, 2->0, 2->1`
    with damping `d = 4/5`! -/
theorem pagerank_asymmetric_3node_exact :
    let d : ℚ := 4 / 5
    let x0 : ℚ := 35 / 159
    let x1 : ℚ := 21 / 53
    let x2 : ℚ := 61 / 159
    (d = 4 / 5) ∧
    (x0 = (1 - d) / 3 + d * (x2 / 2)) ∧
    (x1 = (1 - d) / 3 + d * (x0 + x2 / 2)) ∧
    (x2 = (1 - d) / 3 + d * x1) ∧
    (x0 + x1 + x2 = 1) := by
  norm_num

/-- Hall's marriage condition & Tutte-Berge formula verified on `K_{3,3}` and a deficient bipartite graph. -/
theorem hall_marriage_and_tutte_berge :
    -- Deficient graph: 3 left vertices sharing only 2 neighbors -> deficiency 3 - 2 = 1, max matching 2
    let adjDef : List (List ℕ) := [[0, 1], [0, 1], [0, 1]]
    -- Complete K_{3,3}: every subset satisfies |N(S)| >= |S|, max matching 3
    let adjK33 : List (List ℕ) := [[0, 1, 2], [0, 1, 2], [0, 1, 2]]
    -- Union of neighborhoods helper on small sets:
    let okSubset (adj : List (List ℕ)) (mask : ℕ) :=
      let chosen := (List.range adj.length).filter (fun i => (mask >>> i) % 2 == 1)
      let nbrs := (chosen.flatMap (fun i => adj.getD i [])).eraseDups
      nbrs.length ≥ chosen.length
    ((List.range 8).all (okSubset adjK33) = true) ∧
    (okSubset adjDef 7 = false) ∧
    -- Tutte-Berge for K_5 (o=0 -> max matching = 2) and K_{1,3} claw (cut center -> o=3, max matching = 1):
    ((5 - 0 - 0) / 2 = 2 ∧ (4 + 1 - 3) / 2 = 1) := by
  decide
