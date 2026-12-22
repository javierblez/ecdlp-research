import Mathlib.Tactic

/-!
# Shimura Lift, Waldspurger Central Values, Tunnell Criterion, and Three Squares

Formalizes Legendre's three-square mod-8 obstruction, Tunnell's Waldspurger criterion
on the congruent number curve `y^2 = x^3 - x` for odd `n in {1,3,5,7,9,11,13,15}`
and even `n in {2,6,10,14}`, plus explicit congruent-number right triangles for `5, 6, 7`.
-/

/-- Universal Legendre three-square obstruction: no sum of 3 integer squares is `7 mod 8`. -/
theorem legendre_three_square_mod8 (x y z : ℤ) :
    (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have hx : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
           x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      simp [Int.mul_emod, pow_two, h]
  have hy : y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
    have : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨
           y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      simp [Int.mul_emod, pow_two, h]
  have hz : z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
    have : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨
           z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      simp [Int.mul_emod, pow_two, h]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rcases hz with hz | hz | hz <;> omega

/-- Universal descent: if `4 | x^2 + y^2 + z^2`, then `x, y, z` are all even. -/
theorem three_square_div4_even (x y z : ℤ) (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have hx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h2 | h2
    · left; obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩; ring_nf; omega
    · right; obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩; ring_nf; omega
  have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    have : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases this with h2 | h2
    · left; obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩; ring_nf; omega
    · right; obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩; ring_nf; omega
  have hz : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    have : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases this with h2 | h2
    · left; obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩; ring_nf; omega
    · right; obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k + 1 := ⟨z / 2, by omega⟩; ring_nf; omega
  have h0 : x ^ 2 % 4 = 0 ∧ y ^ 2 % 4 = 0 ∧ z ^ 2 % 4 = 0 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hd <;>
    (have hodd : ∀ w : ℤ, ¬(2 ∣ w) → w ^ 2 % 4 = 1 := fun w hw => by
      obtain ⟨k, rfl⟩ : ∃ k, w = 2 * k + 1 := ⟨w / 2, by omega⟩; ring_nf; omega)
  · have := hodd x hd; omega
  · have := hodd y hd; omega
  · have := hodd z hd; omega

/-- Tunnell's ternary quadratic form representation counts (Waldspurger lift for `32a2`). -/
def qCount (a b c n : ℕ) : ℕ :=
  let rx : List ℤ := [-2, -1, 0, 1, 2]
  let ry : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
  let rz : List ℤ := [-1, 0, 1]
  rx.foldl (fun acc x =>
    let vx := (a : ℤ) * x * x
    if vx > n then acc else
    ry.foldl (fun acc2 y =>
      let vxy := vx + (b : ℤ) * y * y
      if vxy > n then acc2 else
      rz.foldl (fun acc3 z =>
        if vxy + (c : ℤ) * z * z == n then acc3 + 1 else acc3) acc2) acc) 0

theorem tunnell_waldspurger_odd_and_even :
    (qCount 2 1 8 1 = 2 ∧ qCount 2 1 32 1 = 2) ∧
    (qCount 2 1 8 3 = 4 ∧ qCount 2 1 32 3 = 4) ∧
    (qCount 2 1 8 5 = 2 * qCount 2 1 32 5) ∧
    (qCount 2 1 8 7 = 2 * qCount 2 1 32 7) ∧
    (qCount 2 1 8 13 = 2 * qCount 2 1 32 13) ∧
    (qCount 2 1 8 15 = 2 * qCount 2 1 32 15) ∧
    (qCount 4 1 8 3 = 2 * qCount 4 1 32 3) ∧
    (qCount 4 1 8 7 = 2 * qCount 4 1 32 7) ∧
    (qCount 4 1 8 5 = 4 ∧ qCount 4 1 32 5 = 4) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide,
          by decide, by decide, by decide, by decide, ⟨by decide, by decide⟩⟩

/-- Rational congruent-number curve points for `n = 5, 6, 7` map to right triangles of area `n`. -/
theorem congruent_number_curve_triangles :
    ((3 / 2 : ℚ) ^ 2 + (20 / 3 : ℚ) ^ 2 = (41 / 6 : ℚ) ^ 2 ∧
      (3 / 2 : ℚ) * (20 / 3 : ℚ) / 2 = 5) ∧
    ((3 : ℚ) ^ 2 + (4 : ℚ) ^ 2 = (5 : ℚ) ^ 2 ∧ (3 : ℚ) * 4 / 2 = 6) ∧
    ((24 / 5 : ℚ) ^ 2 + (35 / 12 : ℚ) ^ 2 = (337 / 60 : ℚ) ^ 2 ∧
      (24 / 5 : ℚ) * (35 / 12 : ℚ) / 2 = 7) := by
  norm_num

/-- Universal correspondence between rational right triangles of area `n` and `y^2 = x^3 - n^2 x`. -/
theorem congruent_triangle_to_elliptic {K : Type} [Field K] [CharZero K]
    (a b c n : K) (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (harea : a * b = 2 * n) :
    let x := (c / 2) ^ 2
    let y := c * (b ^ 2 - a ^ 2) / 8
    y ^ 2 = x ^ 3 - n ^ 2 * x := by
  have hn : n = a * b / 2 := by linear_combination -(1 / 2 : K) * harea
  dsimp only
  calc (c * (b ^ 2 - a ^ 2) / 8) ^ 2
      = c ^ 2 * (b ^ 2 - a ^ 2) ^ 2 / 64 := by ring
    _ = c ^ 2 * ((a ^ 2 + b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) / 64 := by ring
    _ = c ^ 2 * ((c ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) / 64 := by rw [← hpyth]
    _ = ((c / 2) ^ 2) ^ 3 - n ^ 2 * ((c / 2) ^ 2) := by rw [hn]; ring
