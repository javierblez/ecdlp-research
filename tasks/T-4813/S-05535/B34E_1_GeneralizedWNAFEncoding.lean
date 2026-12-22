import Mathlib.Tactic.Ring

namespace B34E_1

def evalLSB : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 2 * evalLSB ds

def mods2w (w m : ℕ) : ℤ :=
  let r := m % 2 ^ w
  if r < 2 ^ (w - 1) then (r : ℤ) else (r : ℤ) - (2 ^ w : ℤ)

def nextOdd (w m : ℕ) : ℕ :=
  let r := m % 2 ^ w
  if r < 2 ^ (w - 1) then (m - r) / 2 else (m + (2 ^ w - r)) / 2

private lemma pow2_split (w : ℕ) (hw : 2 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  have h1 : w = (w - 1) + 1 := by omega
  conv_lhs => rw [h1, pow_succ, mul_comm]

private lemma pow2_ge2 (w : ℕ) (hw : 2 ≤ w) : 2 ≤ 2 ^ (w - 1) := by
  have h1 : 1 ≤ w - 1 := by omega
  have h2 : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) h1
  simpa using h2

private lemma nextOdd_lt (w m : ℕ) (hw : 2 ≤ w) (_hm : m > 0) (hodd : m % 2 = 1) :
    nextOdd w m < m := by
  unfold nextOdd; dsimp only
  have hsplit := pow2_split w hw
  have hge := pow2_ge2 w hw
  have hmod_lt : m % 2 ^ w < 2 ^ w := Nat.mod_lt m (by omega)
  have hmod_le : m % 2 ^ w ≤ m := Nat.mod_le m (2 ^ w)
  have hmod_pos : 0 < m % 2 ^ w := by
    have h2dvd : 2 ∣ 2 ^ w := ⟨2 ^ (w - 1), hsplit⟩
    have hm2 : (m % 2 ^ w) % 2 = m % 2 := Nat.mod_mod_of_dvd m h2dvd
    omega
  split_ifs with hlt
  · omega
  · -- m + (2^w - r) < 2*m because r >= 2^(w-1) => 2^w - r <= 2^(w-1) <= r <= m, and odd r < 2^w => strict!
    have hr_odd : (m % 2 ^ w) % 2 = 1 := by
      have h2dvd : 2 ∣ 2 ^ w := ⟨2 ^ (w - 1), hsplit⟩
      have hm2 : (m % 2 ^ w) % 2 = m % 2 := Nat.mod_mod_of_dvd m h2dvd
      omega
    have hr_gt : 2 ^ (w - 1) < m % 2 ^ w := by
      have hev : 2 ^ (w - 1) % 2 = 0 := by
        have h1 : w - 1 = (w - 2) + 1 := by omega
        rw [h1, pow_succ]; omega
      omega
    omega

def toWNAF (w : ℕ) (hw : 2 ≤ w) (n : ℕ) : List ℤ :=
  if h0 : n = 0 then []
  else if h2 : n % 2 = 0 then
    0 :: toWNAF w hw (n / 2)
  else
    mods2w w n :: toWNAF w hw (nextOdd w n)
termination_by n
decreasing_by
  · omega
  · exact nextOdd_lt w n hw (by omega) (by omega)

def leadingZeros : ℕ → List ℤ → Prop
  | 0, _ => True
  | _, [] => True
  | k + 1, d :: ds => d = 0 ∧ leadingZeros k ds

private lemma toWNAF_zero (w : ℕ) (hw : 2 ≤ w) : toWNAF w hw 0 = [] := by
  rw [toWNAF]; simp

private lemma toWNAF_leadingZeros (w : ℕ) (hw : 2 ≤ w) :
    ∀ (k n : ℕ), 2 ^ k ∣ n → leadingZeros k (toWNAF w hw n) := by
  intro k
  induction k with
  | zero => intro n _; trivial
  | succ j ih =>
    intro n hdvd
    by_cases hn0 : n = 0
    · rw [hn0, toWNAF_zero]; trivial
    · have h2n : n % 2 = 0 := by
        rcases hdvd with ⟨q, hq⟩
        have h2 : n = 2 * (2 ^ j * q) := by
          calc n = 2 ^ (j + 1) * q := hq
            _ = 2 ^ j * 2 * q := by rw [pow_succ]
            _ = 2 * (2 ^ j * q) := by ring
        omega
      rw [toWNAF]; simp only [hn0, h2n, ↓reduceDIte]
      refine ⟨rfl, ih (n / 2) ?_⟩
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h2 : n = 2 * (2 ^ j * q) := by
        calc n = 2 ^ (j + 1) * q := hq
          _ = 2 ^ j * 2 * q := by rw [pow_succ]
          _ = 2 * (2 ^ j * q) := by ring
      omega

/-- Generalized `w`-NAF (`w ≥ 2`) Computable Encoding, Exact Evaluation, Odd-Digit Bounds &
    `(w - 1)`-Zero Window-Spacing Theorem. -/
theorem generalized_wnaf_encoding (w : ℕ) (hw : 2 ≤ w) :
    (∀ n : ℕ, evalLSB (toWNAF w hw n) = (n : ℤ)) ∧
    (∀ n : ℕ, ∀ d ∈ toWNAF w hw n,
      d = 0 ∨ (d % 2 = 1 ∧ -(2 ^ (w - 1) : ℤ) < d ∧ d < (2 ^ (w - 1) : ℤ))) ∧
    (∀ n : ℕ, n % 2 = 1 →
      leadingZeros (w - 1) (toWNAF w hw (nextOdd w n))) := by
  have hsplit := pow2_split w hw
  have hge := pow2_ge2 w hw
  have heval : ∀ n : ℕ, evalLSB (toWNAF w hw n) = (n : ℤ) := by
    intro n
    refine Nat.strongRecOn n (fun n ih => ?_)
    by_cases hn0 : n = 0
    · rw [hn0, toWNAF_zero]; rfl
    · by_cases h2 : n % 2 = 0
      · rw [toWNAF]; simp only [hn0, h2, ↓reduceDIte]
        simp only [evalLSB, ih (n / 2) (by omega)]; omega
      · rw [toWNAF]; simp only [hn0, h2, ↓reduceDIte]
        have hlt := nextOdd_lt w n hw (by omega) (by omega)
        simp only [evalLSB, ih (nextOdd w n) hlt]
        unfold mods2w nextOdd; dsimp only
        have hmod_le : n % 2 ^ w ≤ n := Nat.mod_le n (2 ^ w)
        have hmod_lt : n % 2 ^ w < 2 ^ w := Nat.mod_lt n (by omega)
        have hr_odd : (n % 2 ^ w) % 2 = 1 := by
          have h2dvd : 2 ∣ 2 ^ w := ⟨2 ^ (w - 1), hsplit⟩
          have hm2 : (n % 2 ^ w) % 2 = n % 2 := Nat.mod_mod_of_dvd n h2dvd
          omega
        split_ifs with hlt2
        · have hev : (n - n % 2 ^ w) % 2 = 0 := by omega
          have h2div : 2 * ((n - n % 2 ^ w) / 2) = n - n % 2 ^ w := by omega
          have h2divZ : (2 : ℤ) * (((n - n % 2 ^ w) / 2 : ℕ) : ℤ) = (n : ℤ) - ((n % 2 ^ w : ℕ) : ℤ) := by omega
          omega
        · have hev : (n + (2 ^ w - n % 2 ^ w)) % 2 = 0 := by omega
          have h2div : 2 * ((n + (2 ^ w - n % 2 ^ w)) / 2) = n + (2 ^ w - n % 2 ^ w) := by omega
          have hcw : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by rw [Nat.cast_pow]; rfl
          omega
  refine ⟨heval, ?_, ?_⟩
  · intro n
    refine Nat.strongRecOn n (fun n ih => ?_)
    intro d hd
    by_cases hn0 : n = 0
    · rw [hn0, toWNAF_zero] at hd; simp at hd
    · by_cases h2 : n % 2 = 0
      · rw [toWNAF] at hd; simp only [hn0, h2, ↓reduceDIte, List.mem_cons] at hd
        rcases hd with rfl | htail
        · exact Or.inl rfl
        · exact ih (n / 2) (by omega) d htail
      · rw [toWNAF] at hd; simp only [hn0, h2, ↓reduceDIte, List.mem_cons] at hd
        rcases hd with rfl | htail
        · right
          unfold mods2w; dsimp only
          have hmod_lt : n % 2 ^ w < 2 ^ w := Nat.mod_lt n (by omega)
          have hr_odd : (n % 2 ^ w) % 2 = 1 := by
            have h2dvd : 2 ∣ 2 ^ w := ⟨2 ^ (w - 1), hsplit⟩
            have hm2 : (n % 2 ^ w) % 2 = n % 2 := Nat.mod_mod_of_dvd n h2dvd
            omega
          have hcw : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by rw [Nat.cast_pow]; rfl
          have hcw1 : ((2 ^ (w - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (w - 1) := by rw [Nat.cast_pow]; rfl
          have hev_pow : (2 ^ w : ℤ) % 2 = 0 := by
            have : (2 ^ w : ℤ) = 2 * (2 ^ (w - 1) : ℤ) := by omega
            omega
          have hr_gt : ∀ h : ¬(n % 2 ^ w < 2 ^ (w - 1)), 2 ^ (w - 1) < n % 2 ^ w := by
            intro h
            have hev : 2 ^ (w - 1) % 2 = 0 := by
              have h1 : w - 1 = (w - 2) + 1 := by omega
              rw [h1, pow_succ]; omega
            omega
          split_ifs with hlt2
          · refine ⟨by omega, by omega, by omega⟩
          · have := hr_gt hlt2
            have hsplitZ : (2 ^ w : ℤ) = 2 * (2 ^ (w - 1) : ℤ) := by omega
            refine ⟨by omega, by omega, by omega⟩
        · exact ih (nextOdd w n) (nextOdd_lt w n hw (by omega) (by omega)) d htail
  · intro n hodd
    apply toWNAF_leadingZeros w hw
    unfold nextOdd; dsimp only
    have hmod_lt : n % 2 ^ w < 2 ^ w := Nat.mod_lt n (by omega)
    have hdiv := Nat.div_add_mod n (2 ^ w)
    split_ifs with hlt2
    · refine ⟨n / 2 ^ w, ?_⟩
      have h2m : 2 ^ w * (n / 2 ^ w) = 2 * (2 ^ (w - 1) * (n / 2 ^ w)) := by rw [hsplit]; ring
      have heq : n - n % 2 ^ w = 2 * (2 ^ (w - 1) * (n / 2 ^ w)) := by omega
      rw [heq, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    · refine ⟨n / 2 ^ w + 1, ?_⟩
      have h2m : 2 ^ w * (n / 2 ^ w) + 2 ^ w = 2 * (2 ^ (w - 1) * (n / 2 ^ w + 1)) := by rw [hsplit]; ring
      have heq : n + (2 ^ w - n % 2 ^ w) = 2 * (2 ^ (w - 1) * (n / 2 ^ w + 1)) := by omega
      rw [heq, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]

end B34E_1
