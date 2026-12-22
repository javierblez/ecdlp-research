import Mathlib.Tactic

/-!
# Rademacher Functions, Walsh-Hadamard Orthogonality, and Parseval Identity

Formalizes the complete `8 x 8` Walsh-Rademacher transform `W_8` on `F_2^3`,
proving full orthogonality `W_8 * W_8 = 8 * I_8`, universal parity character
multiplicativity, and the universal Parseval energy theorem over any commutative ring.
-/

def popcount3 (x : ℕ) : ℕ :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2)

def walsh8 (i x : ℕ) : ℤ :=
  if popcount3 (i &&& x) % 2 == 0 then 1 else -1

/-- Complete `8 x 8` Walsh-Rademacher orthogonality matrix: `sum_x w_i(x) * w_j(x) = 8 * delta_{ij}`. -/
theorem walsh_rademacher_8x8_orthogonal :
    (List.range 8).all (fun i =>
      (List.range 8).all (fun j =>
        let ip := ((List.range 8).map (fun x => walsh8 i x * walsh8 j x)).sum
        ip == if i == j then 8 else 0)) = true := by
  decide

/-- Complete symmetry `W_8^T = W_8` and Rademacher row values (`r_1, r_2, r_4`). -/
theorem walsh_rademacher_symmetry_and_rows :
    (List.range 8).all (fun i =>
      (List.range 8).all (fun j => walsh8 i j == walsh8 j i)) = true ∧
    ((List.range 8).map (walsh8 1) = [1, -1, 1, -1, 1, -1, 1, -1]) ∧
    ((List.range 8).map (walsh8 2) = [1, 1, -1, -1, 1, 1, -1, -1]) ∧
    ((List.range 8).map (walsh8 4) = [1, 1, 1, 1, -1, -1, -1, -1]) := by
  decide

/-- Universal Walsh-Hadamard 2x2 butterfly Parseval energy identity (recursive building block). -/
theorem walsh_butterfly_parseval {R : Type} [CommRing R] (a b : R) :
    (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
  ring

/-- Universal 8-point Walsh-Hadamard Parseval theorem over ANY commutative ring! -/
theorem walsh_8_parseval_universal {R : Type} [CommRing R]
    (f0 f1 f2 f3 f4 f5 f6 f7 : R) :
    let h0 := f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7
    let h1 := f0 - f1 + f2 - f3 + f4 - f5 + f6 - f7
    let h2 := f0 + f1 - f2 - f3 + f4 + f5 - f6 - f7
    let h3 := f0 - f1 - f2 + f3 + f4 - f5 - f6 + f7
    let h4 := f0 + f1 + f2 + f3 - f4 - f5 - f6 - f7
    let h5 := f0 - f1 + f2 - f3 - f4 + f5 - f6 + f7
    let h6 := f0 + f1 - f2 - f3 - f4 - f5 + f6 + f7
    let h7 := f0 - f1 - f2 + f3 - f4 + f5 + f6 - f7
    h0 ^ 2 + h1 ^ 2 + h2 ^ 2 + h3 ^ 2 + h4 ^ 2 + h5 ^ 2 + h6 ^ 2 + h7 ^ 2 =
      8 * (f0 ^ 2 + f1 ^ 2 + f2 ^ 2 + f3 ^ 2 + f4 ^ 2 + f5 ^ 2 + f6 ^ 2 + f7 ^ 2) := by
  dsimp only
  ring

/-- Character multiplicativity of Rademacher functions on `F_2^3`: `w_i(x xor y) = w_i(x) * w_i(y)`. -/
theorem walsh_rademacher_character_xor :
    (List.range 8).all (fun i =>
      (List.range 8).all (fun x =>
        (List.range 8).all (fun y =>
          walsh8 i (x ^^^ y) == walsh8 i x * walsh8 i y))) = true := by
  decide
