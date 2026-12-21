import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B17G_1

/-- Little-endian radix-`B` evaluation `∑ i, ds[i] * B^i`. -/
def evalRadix (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + B * evalRadix B ds

/-- Constant-time signed-digit Booth / radix-`2*H` recoding (`H = 2^(w-1)`):
    maps unsigned digits in `[0, 2*H)` with incoming carry `c ∈ {0, 1}` to signed digits in `(-H, H]`
    (halving the scalar-multiplication lookup table using free point negation `-P`). -/
def boothRecode (H : ℤ) (c : ℤ) : List ℤ → List ℤ
  | [] => if c = 0 then [] else [c]
  | d :: ds =>
      let v := d + c
      if v ≤ H then v :: boothRecode H 0 ds
      else (v - 2 * H) :: boothRecode H 1 ds

/-- Exact value preservation of signed-digit Booth recoding for ANY radix `2*H`, carry `c`,
    and arbitrary-length digit list `ds : List ℤ`. -/
theorem boothRecode_preserves_value (H : ℤ) :
    ∀ (ds : List ℤ) (c : ℤ), evalRadix (2 * H) (boothRecode H c ds) = evalRadix (2 * H) ds + c
  | [], c => by
      unfold boothRecode evalRadix
      split_ifs with hc
      · subst hc; ring
      · unfold evalRadix; ring
  | d :: ds, c => by
      simp only [boothRecode]
      split_ifs with hle
      · simp only [evalRadix]
        rw [boothRecode_preserves_value H ds 0]
        ring
      · simp only [evalRadix]
        rw [boothRecode_preserves_value H ds 1]
        ring

/-- Tight signed-digit bound of Booth recoding: for `H ≥ 1`, every unsigned digit `0 ≤ d < 2*H`,
    and carry `c = 0 ∨ c = 1`, every emitted signed digit `s` satisfies `-H < s ∧ s ≤ H`. -/
theorem boothRecode_digit_bounds (H : ℤ) (hH : 1 ≤ H) :
    ∀ (ds : List ℤ) (c : ℤ), (c = 0 ∨ c = 1) → (∀ d ∈ ds, 0 ≤ d ∧ d < 2 * H) →
      ∀ s ∈ boothRecode H c ds, -H < s ∧ s ≤ H
  | [], c, hc, _, s, hs => by
      unfold boothRecode at hs
      split_ifs at hs with hc0
      · simp at hs
      · simp at hs; subst hs
        rcases hc with rfl | rfl
        · exact absurd rfl hc0
        · constructor <;> linarith
  | d :: ds, c, hc, hds, s, hs => by
      have hd := hds d (List.mem_cons_self ..)
      have hds' : ∀ x ∈ ds, 0 ≤ x ∧ x < 2 * H := fun x hx => hds x (List.mem_cons_of_mem d hx)
      unfold boothRecode at hs
      dsimp only at hs
      split_ifs at hs with hle
      · rw [List.mem_cons] at hs
        rcases hs with rfl | htail
        · rcases hc with rfl | rfl <;> constructor <;> linarith
        · exact boothRecode_digit_bounds H hH ds 0 (Or.inl rfl) hds' s htail
      · rw [List.mem_cons] at hs
        rcases hs with rfl | htail
        · rcases hc with rfl | rfl <;> constructor <;> linarith
        · exact boothRecode_digit_bounds H hH ds 1 (Or.inr rfl) hds' s htail

end B17G_1
