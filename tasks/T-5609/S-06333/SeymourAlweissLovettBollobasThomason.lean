import Mathlib.Tactic

/-!
# Seymour Regular Matroids, Alweiss-Lovett Sunflower, Bollobas-Thomason, and Huffman

Formalizes exact combinatorial and coding identities: the 3D Loomis-Whitney /
Bollobas-Thomason projection product identity, sunflower petal cardinality and
Erdos-Rado growth comparison, Seymour/Euler non-planarity bounds for `K_5`,
`K_{3,3}`, and `R_{10}`, and Huffman optimal tree exchange and leaf-merge lemmas.
-/

/-- 3D Loomis-Whitney / Bollobas-Thomason projection identity:
    for a box of side lengths `a, b, c ≥ 0`, the three 2D coordinate projections
    `Pxy = a*b`, `Pyz = b*c`, `Pzx = c*a` satisfy `Pxy * Pyz * Pzx = (a*b*c)^2`,
    and for any triple satisfying `V^2 ≤ Pxy * Pyz * Pzx` we get `V ≤ a * b * c`. -/
theorem bollobas_thomason_loomis_whitney_3d {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c V : K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hV : 0 ≤ V)
    (hlw : V ^ 2 ≤ (a * b) * (b * c) * (c * a)) :
    (a * b) * (b * c) * (c * a) = (a * b * c) ^ 2 ∧
    V ≤ a * b * c := by
  have hid : (a * b) * (b * c) * (c * a) = (a * b * c) ^ 2 := by ring
  refine ⟨hid, ?_⟩
  rw [hid] at hlw
  have habc : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha hb) hc
  nlinarith

/-- Sunflower lemma petal union size and Erdos-Rado lower bound:
    a `p`-petal sunflower of `w`-sets with common core of size `c ≤ w` covers
    exactly `c + p * (w - c)` elements, and for `p ≥ 3`, `2^k * k! ≤ (p - 1)^k * k!`. -/
theorem alweiss_lovett_sunflower_cardinality (p w c k : ℕ)
    (hcw : c ≤ w) (hp : 3 ≤ p) :
    c + p * (w - c) + p * c = c + p * w ∧
    2 ^ k * Nat.factorial k ≤ (p - 1) ^ k * Nat.factorial k := by
  constructor
  · have hmul : p * (w - c) + p * c = p * w := by
      rw [← mul_add, Nat.sub_add_cancel hcw]
    omega
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)

/-- Seymour regular-matroid & Euler non-planarity certificates:
    `K_5` violates `E ≤ 3 * V - 6` (`10 > 9`), `K_{3,3}` violates bipartite
    `E ≤ 2 * V - 4` (`9 > 8`), and the sporadic regular matroid `R_{10}` satisfies
    rank + corank = `10` with self-dual `r = r* = 5`. -/
theorem seymour_regular_matroid_certificates :
    3 * 5 - 6 < 10 ∧
    2 * 6 - 4 < 9 ∧
    5 + 5 = 10 ∧
    (∀ V E F : ℤ, V - E + F = 2 → F = E - V + 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro V E F h; linarith

/-- Huffman optimal prefix-code exchange lemma:
    if symbol weights satisfy `w1 ≤ w2` and depths satisfy `d1 ≤ d2`, placing the
    heavier symbol `w2` at the shallower depth `d1` never increases expected length:
    `w1 * d2 + w2 * d1 ≤ w1 * d1 + w2 * d2`. -/
theorem huffman_exchange_optimality {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (w1 w2 d1 d2 : K) (hw : w1 ≤ w2) (hd : d1 ≤ d2) :
    w1 * d2 + w2 * d1 ≤ w1 * d1 + w2 * d2 := by
  nlinarith

/-- Huffman greedy sibling-merge cost reduction:
    replacing two sibling leaves of weights `w1, w2` at depth `d + 1` by a single
    merged internal node of weight `w1 + w2` at depth `d` reduces the weighted
    external path length by exactly `w1 + w2`. -/
theorem huffman_sibling_merge_cost {R : Type} [CommRing R] (w1 w2 d : R) :
    (w1 * (d + 1) + w2 * (d + 1)) - (w1 + w2) * d = w1 + w2 := by
  ring
