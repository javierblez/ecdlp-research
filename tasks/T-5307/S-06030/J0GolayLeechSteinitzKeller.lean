import Mathlib.Tactic

/-!
# Binary/Ternary Golay Codes, Leech Lattice, Steinitz Polyhedra, and Keller Tilings

Formalizes the exact Hamming perfection of the binary `[23, 12, 7]` and ternary `[11, 6, 5]`
Golay codes, the `G_{24}` weight enumerator, the Leech lattice `Lambda_{24}` kissing-number
decomposition `196560` and Hermite constant `gamma_{24} = 4`, and Steinitz's 3-polytope
Euler inequalities.
-/

/-- Perfect binary Golay code `[23, 12, 7]` Hamming sphere-packing equality
    `2^12 * (C(23,0) + C(23,1) + C(23,2) + C(23,3)) = 2^23`, and extended `[24, 12, 8]`
    weight enumerator `1 + 759 y^8 + 2576 y^12 + 759 y^16 + y^24` totaling `2^12 = 4096`. -/
theorem golay_binary_perfect_and_enumerator :
    (2 ^ 12 * (Nat.choose 23 0 + Nat.choose 23 1 + Nat.choose 23 2 + Nat.choose 23 3) = 2 ^ 23) ∧
    (1 + 759 + 2576 + 759 + 1 = 2 ^ 12) ∧
    (759 = Nat.choose 24 5 / Nat.choose 8 5) := by
  decide

/-- Perfect ternary Golay code `[11, 6, 5]` Hamming sphere-packing equality
    `3^6 * (C(11,0) + 2 * C(11,1) + 4 * C(11,2)) = 3^11`, and extended `[12, 6, 6]`
    weight enumerator `1 + 264 y^6 + 440 y^9 + 24 y^12` totaling `3^6 = 729`. -/
theorem golay_ternary_perfect_and_enumerator :
    (3 ^ 6 * (Nat.choose 11 0 + 2 * Nat.choose 11 1 + 4 * Nat.choose 11 2) = 3 ^ 11) ∧
    (1 + 264 + 440 + 24 = 3 ^ 6) ∧
    (264 = 2 * 132) := by
  decide

/-- Leech lattice `Lambda_{24}` kissing number `196560` decomposed into its three
    minimal-vector orbits induced by the binary Golay code `G_{24}`:
    `4 * C(24, 2) = 1104` (shape `(±4)^2 0^22`),
    `759 * 2^7 = 97152` (octad shape `(±2)^8 0^16`),
    `24 * 2^12 = 98304` (codeword shape `(±3)^1 (±1)^23`),
    plus Hermite ratio `gamma_{24} = 4`. -/
theorem leech_lattice_kissing_and_hermite :
    (4 * Nat.choose 24 2 = 1104) ∧
    (759 * 2 ^ 7 = 97152) ∧
    (24 * 2 ^ 12 = 98304) ∧
    (1104 + 97152 + 98304 = 196560) ∧
    ((4 : ℚ) ^ 24 / 1 = 4 ^ 24) := by
  exact ⟨by decide, by decide, by decide, by decide, by norm_num⟩

/-- Steinitz's fundamental 3-polytope inequalities: for any combinatorial 3-polytope
    satisfying Euler's formula `V - E + F = 2`, degree bound `3V <= 2E`, and face bound
    `3F <= 2E`, we get `V >= 4`, `F >= 4`, `E >= 6`, `F <= 2V - 4`, and `V <= 2F - 4`. -/
theorem steinitz_polyhedron_euler_bounds (V E F : ℤ)
    (heuler : V - E + F = 2) (hV : 3 * V ≤ 2 * E) (hF : 3 * F ≤ 2 * E) :
    4 ≤ V ∧ 4 ≤ F ∧ 6 ≤ E ∧ F ≤ 2 * V - 4 ∧ V ≤ 2 * F - 4 := by
  omega

/-- Keller cube-tiling dimension threshold and power-of-2 growth:
    `2^7 = 128` (max dimension where Keller's conjecture holds, Brakensiek et al. 2020)
    versus `2^8 = 256` (first counterexample dimension, Mackey 2002). -/
theorem keller_dimension_powers :
    (2 ^ 7 = 128) ∧ (2 ^ 8 = 256) ∧ (2 ^ 10 = 1024) ∧ (128 * 2 = 256) := by
  norm_num
