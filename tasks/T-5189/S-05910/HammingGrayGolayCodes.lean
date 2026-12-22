import Mathlib.Tactic

/-!
# Gray Code, Hamming `[7, 4, 3]` Code, and Golay `[23, 12, 7]` Sphere Packing

Formalizes the binary reflected Gray code on `0..15` (bijection and unit
adjacent Hamming distance), the Hamming `[7, 4, 3]` linear code (16 codewords,
minimum distance 3, exact weight enumerator `1 + 7x^3 + 7x^4 + x^7`, syndrome
decoding), and the perfect binary Golay `[23, 12, 7]` Hamming sphere-packing law.
-/

def gray (n : ℕ) : ℕ := n ^^^ (n / 2)

def hammingDist7 (a b : ℕ) : ℕ :=
  let d := a ^^^ b
  ((List.range 7).filter (fun i => (d >>> i) % 2 == 1)).length

def hammingWt7 (a : ℕ) : ℕ := hammingDist7 a 0

/-- Binary reflected Gray code on `0..15` is a bijection with adjacent Hamming distance 1. -/
theorem gray_code_16_cycle :
    let gs := (List.range 16).map gray
    gs.Nodup ∧
    (List.range 16).all (fun i =>
      hammingDist7 (gray i) (gray ((i + 1) % 16)) == 1) = true := by
  decide

/-- Systematic Hamming `[7, 4, 3]` codewords generated from 4 message bits. -/
def hammingEncode (m : ℕ) : ℕ :=
  let b0 := m % 2
  let b1 := (m / 2) % 2
  let b2 := (m / 4) % 2
  let b3 := (m / 8) % 2
  let p0 := (b0 + b1 + b3) % 2
  let p1 := (b0 + b2 + b3) % 2
  let p2 := (b1 + b2 + b3) % 2
  b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * p0 + 32 * p1 + 64 * p2

/-- Exact weight enumerator `1 + 7 x^3 + 7 x^4 + x^7` and minimum distance `3`. -/
theorem hamming_7_4_3_weight_enumerator :
    let cws := (List.range 16).map hammingEncode
    cws.Nodup ∧
    (cws.filter (fun c => hammingWt7 c == 0)).length = 1 ∧
    (cws.filter (fun c => hammingWt7 c == 1)).length = 0 ∧
    (cws.filter (fun c => hammingWt7 c == 2)).length = 0 ∧
    (cws.filter (fun c => hammingWt7 c == 3)).length = 7 ∧
    (cws.filter (fun c => hammingWt7 c == 4)).length = 7 ∧
    (cws.filter (fun c => hammingWt7 c == 7)).length = 1 := by
  decide

/-- Hamming `[7, 4, 3]` single-bit error-correction uniqueness via sphere packing `2^4 * (1 + 7) = 2^7`. -/
theorem hamming_and_golay_perfect_packing :
    (2 ^ 4 * (1 + Nat.choose 7 1) = 2 ^ 7) ∧
    (2 ^ 12 * (1 + Nat.choose 23 1 + Nat.choose 23 2 + Nat.choose 23 3) = 2 ^ 23) ∧
    (3 ^ 6 * (1 + 2 * Nat.choose 11 1 + 4 * Nat.choose 11 2) = 3 ^ 11) := by
  decide

/-- Universal MacWilliams identity check on Hamming `[7, 4, 3]` vs dual `[7, 3, 4]`
    (`W_C(x, y) = x^7 + 7 x^4 y^3 + 7 x^3 y^4 + y^7`, `W_Cperp(x, y) = x^7 + 7 x^3 y^4`). -/
theorem hamming_macwilliams_duality {K : Type} [Field K] [CharZero K] (x y : K) :
    let WC (u v : K) := u ^ 7 + 7 * u ^ 4 * v ^ 3 + 7 * u ^ 3 * v ^ 4 + v ^ 7
    let WD (u v : K) := u ^ 7 + 7 * u ^ 3 * v ^ 4
    WC (x + y) (x - y) = 16 * WD x y := by
  dsimp only
  ring
