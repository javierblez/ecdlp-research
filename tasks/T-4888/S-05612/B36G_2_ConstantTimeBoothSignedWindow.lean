import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B36G_2

def evalRadix (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + B * evalRadix B ds

/-- Constant-time signed-Booth fixed-window `w`-bit scalar recoding (`k` windows, radix `2^w`). -/
def boothRecode (w : ℕ) : ℕ → ℕ → List ℤ × ℕ
  | 0, n => ([], n)
  | k + 1, n =>
    let B := 2 ^ w
    let H := 2 ^ (w - 1)
    let r := n % B
    let d : ℤ := if r < H then (r : ℤ) else (r : ℤ) - (B : ℤ)
    let n' : ℕ := if r < H then n / B else n / B + 1
    let (ds, c) := boothRecode w k n'
    (d :: ds, c)

private lemma pow2_split (w : ℕ) (hw : 2 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  have h1 : w = (w - 1) + 1 := by omega
  conv_lhs => rw [h1, pow_succ, mul_comm]

private lemma pow2_ge2 (w : ℕ) (hw : 2 ≤ w) : 2 ≤ 2 ^ (w - 1) := by
  have h1 : 1 ≤ w - 1 := by omega
  have h2 : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) h1
  simpa using h2

/-- Constant-Time Signed-Booth Fixed-Window `w`-Bit Scalar Recoding Length-Invariance, Radix-`2^w`
    Evaluation, Zero-Carry Full Recovery & Signed-Digit Bound Theorem (`∀ w ≥ 2`). -/
theorem constant_time_booth_signed_window_recoding (w : ℕ) (hw : 2 ≤ w) :
    (∀ k n : ℕ, (boothRecode w k n).1.length = k) ∧
    (∀ k n : ℕ, evalRadix (2 ^ w : ℤ) (boothRecode w k n).1 +
      ((2 ^ w : ℤ) ^ k) * ((boothRecode w k n).2 : ℤ) = (n : ℤ)) ∧
    (∀ k n : ℕ, n ≤ (2 ^ w) ^ k →
      (boothRecode w (k + 1) n).2 = 0 ∧
      evalRadix (2 ^ w : ℤ) (boothRecode w (k + 1) n).1 = (n : ℤ)) ∧
    (∀ k n : ℕ, ∀ d ∈ (boothRecode w k n).1,
      -(2 ^ (w - 1) : ℤ) ≤ d ∧ d < (2 ^ (w - 1) : ℤ)) := by
  have hsplit := pow2_split w hw
  have hHge2 := pow2_ge2 w hw
  have hBpos : 0 < 2 ^ w := by omega
  have hlen : ∀ k n : ℕ, (boothRecode w k n).1.length = k := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ j ih =>
      intro n; unfold boothRecode; dsimp only; rw [List.length_cons, ih]
  have heval : ∀ k n : ℕ, evalRadix (2 ^ w : ℤ) (boothRecode w k n).1 +
      ((2 ^ w : ℤ) ^ k) * ((boothRecode w k n).2 : ℤ) = (n : ℤ) := by
    intro k
    induction k with
    | zero => intro n; simp [boothRecode, evalRadix]
    | succ j ih =>
      intro n
      unfold boothRecode; dsimp only [evalRadix]
      have hdiv := Nat.div_add_mod n (2 ^ w)
      have hcw : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by rw [Nat.cast_pow]; rfl
      split_ifs with hlt
      · have hrec := ih (n / 2 ^ w)
        calc ((n % 2 ^ w : ℕ) : ℤ) + (2 ^ w : ℤ) * evalRadix (2 ^ w : ℤ) (boothRecode w j (n / 2 ^ w)).1 +
              (2 ^ w : ℤ) ^ (j + 1) * ((boothRecode w j (n / 2 ^ w)).2 : ℤ)
            = ((n % 2 ^ w : ℕ) : ℤ) + (2 ^ w : ℤ) *
                (evalRadix (2 ^ w : ℤ) (boothRecode w j (n / 2 ^ w)).1 +
                 (2 ^ w : ℤ) ^ j * ((boothRecode w j (n / 2 ^ w)).2 : ℤ)) := by ring
          _ = ((n % 2 ^ w : ℕ) : ℤ) + (2 ^ w : ℤ) * ((n / 2 ^ w : ℕ) : ℤ) := by rw [hrec]
          _ = (n : ℤ) := by
                have hdivZ : ((2 ^ w : ℕ) : ℤ) * ((n / 2 ^ w : ℕ) : ℤ) + ((n % 2 ^ w : ℕ) : ℤ) = (n : ℤ) := by
                  exact_mod_cast hdiv
                rw [hcw] at hdivZ; linarith
      · have hrec := ih (n / 2 ^ w + 1)
        calc (((n % 2 ^ w : ℕ) : ℤ) - ((2 ^ w : ℕ) : ℤ)) +
              (2 ^ w : ℤ) * evalRadix (2 ^ w : ℤ) (boothRecode w j (n / 2 ^ w + 1)).1 +
              (2 ^ w : ℤ) ^ (j + 1) * ((boothRecode w j (n / 2 ^ w + 1)).2 : ℤ)
            = (((n % 2 ^ w : ℕ) : ℤ) - (2 ^ w : ℤ)) + (2 ^ w : ℤ) *
                (evalRadix (2 ^ w : ℤ) (boothRecode w j (n / 2 ^ w + 1)).1 +
                 (2 ^ w : ℤ) ^ j * ((boothRecode w j (n / 2 ^ w + 1)).2 : ℤ)) := by rw [hcw]; ring
          _ = (((n % 2 ^ w : ℕ) : ℤ) - (2 ^ w : ℤ)) + (2 ^ w : ℤ) * (((n / 2 ^ w + 1 : ℕ) : ℤ)) := by rw [hrec]
          _ = (n : ℤ) := by
                have hdivZ : ((2 ^ w : ℕ) : ℤ) * ((n / 2 ^ w : ℕ) : ℤ) + ((n % 2 ^ w : ℕ) : ℤ) = (n : ℤ) := by
                  exact_mod_cast hdiv
                rw [hcw] at hdivZ; push_cast; linarith
  have hcarry0 : ∀ k n : ℕ, n ≤ (2 ^ w) ^ k → (boothRecode w (k + 1) n).2 = 0 := by
    intro k
    induction k with
    | zero =>
      intro n hn
      simp only [pow_zero] at hn
      unfold boothRecode; dsimp only
      have hltH : n < 2 ^ (w - 1) := by omega
      have hmod : n % 2 ^ w = n := Nat.mod_eq_of_lt (by omega)
      have hdiv0 : n / 2 ^ w = 0 := Nat.div_eq_of_lt (by omega)
      rw [hmod, if_pos hltH, hdiv0]; rfl
    | succ j ih =>
      intro n hn
      unfold boothRecode; dsimp only
      have hstep : (2 ^ w) ^ (j + 1) = 2 ^ w * (2 ^ w) ^ j := by rw [pow_succ, mul_comm]
      have hdiv := Nat.div_add_mod n (2 ^ w)
      split_ifs with hlt
      · apply ih
        have hq : n / 2 ^ w ≤ (2 ^ w) ^ j := by
          by_contra hgt
          have h1 : 2 ^ w * ((2 ^ w) ^ j + 1) ≤ 2 ^ w * (n / 2 ^ w) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2 : 2 ^ w * ((2 ^ w) ^ j + 1) = 2 ^ w * (2 ^ w) ^ j + 2 ^ w := by ring
          omega
        exact hq
      · apply ih
        have hq : n / 2 ^ w + 1 ≤ (2 ^ w) ^ j := by
          by_contra hgt
          have h1 : 2 ^ w * (2 ^ w) ^ j ≤ 2 ^ w * (n / 2 ^ w) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        exact hq
  refine ⟨hlen, heval, ?_, ?_⟩
  · intro k n hn
    have hc := hcarry0 k n hn
    refine ⟨hc, ?_⟩
    have he := heval (k + 1) n
    rw [hc] at he; simp at he; exact he
  · intro k
    induction k with
    | zero => intro n d hd; simp [boothRecode] at hd
    | succ j ih =>
      intro n d hd
      unfold boothRecode at hd; dsimp only at hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | htail
      · have hmod_lt : n % 2 ^ w < 2 ^ w := Nat.mod_lt n hBpos
        have hcw : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by rw [Nat.cast_pow]; rfl
        have hcw1 : ((2 ^ (w - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (w - 1) := by rw [Nat.cast_pow]; rfl
        split_ifs with hlt
        · omega
        · omega
      · split_ifs at htail with hlt
        · exact ih (n / 2 ^ w) d htail
        · exact ih (n / 2 ^ w + 1) d htail

end B36G_2
