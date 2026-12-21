import Mathlib

/-!
# Optimal Signed-Digit & `j = 0` GLV Scalar Multiplication:
# Reitwiesner NAF / `w`-NAF, Solinas (2001) Joint Sparse Form (`JSF`), &
# Gallant-Lambert-Vanstone (`GLV`, CRYPTO 2001) 2D Babai Lattice Decomposition

Standalone Lean 4 + Mathlib formalization of signed-digit scalar representations and
`j = 0` CM endomorphism decomposition for elliptic-curve scalar multiplication:

1. **Reitwiesner (1960) Non-Adjacent Form (`NAF`) & Windowed `w`-NAF**:
   - Constructive `nafEncode : ℕ → List ℤ` with exact evaluation `evalBits (nafEncode n) = n`,
     valid NAF invariant `IsNAF (nafEncode n)` (digits in `{-1, 0, 1}`, no two adjacent nonzero digits),
     and canonicality (no trailing zero).
   - **Exact Reitwiesner Uniqueness Theorem (`naf_unique`)**: any two canonical NAF lists with
     equal integer evaluation are identical (`l1 = l2`).
   - Exact worst-case Hamming-weight bound `2 * hammingWeight l ≤ l.length + 1` for NAF, and
     generalized `w`-NAF bound `w * hammingWeight l ≤ l.length + w - 1` (`w ≥ 1`).
2. **Solinas (2001) Joint Sparse Form (`JSF`) & Simultaneous Dual-Scalar Multiplication**:
   - `IsJSF` (columns in `{-1, 0, 1}^2`, among every 3 consecutive columns at least one is `(0, 0)`).
   - Exact joint Hamming-weight upper bound `3 * jointWeight l ≤ 2 * l.length + 2`.
   - Simultaneous double-and-add evaluator `ecJointEval l P Q` over any additive group `G`,
     proved exact: `ecJointEval l P Q = evalBits (l.map Prod.fst) • P + evalBits (l.map Prod.snd) • Q`.
3. **Gallant-Lambert-Vanstone (`GLV`, CRYPTO 2001) `j = 0` 2D Babai Lattice Decomposition**:
   - Exact integer nearest-plane rounding `roundDiv num den = (2 * num + den) / (2 * den)`
     with certified rational rounding error `|(num : ℚ) / den - roundDiv num den| ≤ 1 / 2`.
   - For ANY 2D GLV lattice basis `(a1, b1), (a2, b2)` satisfying `r ∣ (a1 + b1 * λ)`,
     `r ∣ (a2 + b2 * λ)`, and determinant `a1 * b2 - b1 * a2 = r` (`r > 0`):
     - Exact modular congruence `k1 + k2 * λ ≡ k [ZMOD r]`.
     - Exact Cramer error formulas `(k1 : ℚ) = e1 * a1 + e2 * a2`, `(k2 : ℚ) = e1 * b1 + e2 * b2`.
     - **Exact Babai `L1` Norm Bounds**: `|(k1 : ℚ)| ≤ (|a1| + |a2|) / 2` and `|(k2 : ℚ)| ≤ (|b1| + |b2|) / 2`.
     - End-to-end `j = 0` elliptic-curve endomorphism identity `[k]P = k1 • P + k2 • φ(P)`
       combined with simultaneous dual-scalar evaluation `ecJointEval`.

Zero `sorry`, zero custom axioms, strictly core axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace SignedDigitAndGLV

/-! ## Section 1: Reitwiesner (1960) Non-Adjacent Form (`NAF`) & Windowed `w`-NAF -/

/-- Little-endian binary evaluation of a signed-digit list `∑ d_i * 2^i`. -/
def evalBits : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 2 * evalBits ds

/-- Signed digit belongs to `{-1, 0, 1}`. -/
def IsSignedBit (d : ℤ) : Prop := d = -1 ∨ d = 0 ∨ d = 1

/-- Non-Adjacent Form (`NAF`): all digits in `{-1, 0, 1}` and no two adjacent digits are both nonzero. -/
def IsNAF : List ℤ → Prop
  | [] => True
  | [d] => IsSignedBit d
  | d1 :: d2 :: rest => IsSignedBit d1 ∧ (d1 = 0 ∨ d2 = 0) ∧ IsNAF (d2 :: rest)

/-- Canonical digit list: empty or last (most-significant) digit is nonzero. -/
def IsCanonical : List ℤ → Prop
  | [] => True
  | [d] => d ≠ 0
  | _ :: d2 :: rest => IsCanonical (d2 :: rest)

/-- Hamming weight (number of nonzero digits). -/
def hammingWeight : List ℤ → ℕ
  | [] => 0
  | d :: ds => (if d ≠ 0 then 1 else 0) + hammingWeight ds

/-- Constructive Reitwiesner (1960) NAF encoder for natural numbers `n : ℕ`. -/
def nafEncode : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      0 :: nafEncode ((n + 1) / 2)
    else if (n + 1) % 4 = 1 then
      1 :: nafEncode ((n + 1 - 1) / 2)
    else
      (-1) :: nafEncode ((n + 1 + 1) / 2)
termination_by n => n
decreasing_by
  all_goals omega

/-- **Constructive NAF Evaluation Correctness**: `evalBits (nafEncode n) = (n : ℤ)` for all `n : ℕ`. -/
theorem nafEncode_eval : ∀ n : ℕ, evalBits (nafEncode n) = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [nafEncode, evalBits]
    | succ m =>
      rw [nafEncode]
      by_cases h2 : (m + 1) % 2 = 0
      · simp only [h2, ↓reduceIte, evalBits]
        rw [ih ((m + 1) / 2) (by omega)]
        omega
      · simp only [h2, ↓reduceIte]
        by_cases h4 : (m + 1) % 4 = 1
        · simp only [h4, ↓reduceIte, evalBits]
          rw [ih ((m + 1 - 1) / 2) (by omega)]
          omega
        · simp only [h4, ↓reduceIte, evalBits]
          rw [ih ((m + 1 + 1) / 2) (by omega)]
          omega

/-- Helper: when `n` is even (`2 ∣ n`), `nafEncode n` either is `[]` or starts with `0`. -/
private theorem nafEncode_head_zero_of_even {n : ℕ} (heven : n % 2 = 0) :
    nafEncode n = [] ∨ ∃ rest, nafEncode n = 0 :: rest := by
  cases n with
  | zero => left; simp [nafEncode]
  | succ m =>
    right
    rw [nafEncode]
    simp only [heven, ↓reduceIte]
    exact ⟨nafEncode ((m + 1) / 2), rfl⟩

/-- **Constructive NAF Invariant**: `nafEncode n` is ALWAYS a valid NAF for every `n : ℕ`. -/
theorem nafEncode_isNAF : ∀ n : ℕ, IsNAF (nafEncode n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [nafEncode, IsNAF]
    | succ m =>
      rw [nafEncode]
      by_cases h2 : (m + 1) % 2 = 0
      · simp only [h2, ↓reduceIte]
        have hsub := ih ((m + 1) / 2) (by omega)
        cases hlst : nafEncode ((m + 1) / 2) with
        | nil => simp [IsNAF, IsSignedBit]
        | cons d rest =>
          rw [hlst] at hsub
          exact ⟨Or.inr (Or.inl rfl), Or.inl rfl, hsub⟩
      · simp only [h2, ↓reduceIte]
        by_cases h4 : (m + 1) % 4 = 1
        · simp only [h4, ↓reduceIte]
          have hsub := ih ((m + 1 - 1) / 2) (by omega)
          have hev : ((m + 1 - 1) / 2) % 2 = 0 := by omega
          rcases nafEncode_head_zero_of_even hev with hnil | ⟨rest, hcons⟩
          · rw [hnil]; simp [IsNAF, IsSignedBit]
          · rw [hcons] at hsub ⊢
            exact ⟨Or.inr (Or.inr rfl), Or.inr rfl, hsub⟩
        · simp only [h4, ↓reduceIte]
          have hsub := ih ((m + 1 + 1) / 2) (by omega)
          have hev : ((m + 1 + 1) / 2) % 2 = 0 := by omega
          rcases nafEncode_head_zero_of_even hev with hnil | ⟨rest, hcons⟩
          · rw [hnil]; simp [IsNAF, IsSignedBit]
          · rw [hcons] at hsub ⊢
            exact ⟨Or.inl rfl, Or.inr rfl, hsub⟩

/-- **Constructive NAF Canonicality**: `nafEncode n` has no trailing zero for every `n : ℕ`. -/
theorem nafEncode_canonical : ∀ n : ℕ, IsCanonical (nafEncode n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [nafEncode, IsCanonical]
    | succ m =>
      rw [nafEncode]
      by_cases h2 : (m + 1) % 2 = 0
      · simp only [h2, ↓reduceIte]
        have hpos : 0 < (m + 1) / 2 := by omega
        have hsub := ih ((m + 1) / 2) (by omega)
        cases hlst : nafEncode ((m + 1) / 2) with
        | nil =>
          exfalso
          have hev := nafEncode_eval ((m + 1) / 2)
          rw [hlst] at hev
          simp [evalBits] at hev
          omega
        | cons d rest =>
          rw [hlst] at hsub
          exact hsub
      · simp only [h2, ↓reduceIte]
        by_cases h4 : (m + 1) % 4 = 1
        · simp only [h4, ↓reduceIte]
          have hsub := ih ((m + 1 - 1) / 2) (by omega)
          cases hlst : nafEncode ((m + 1 - 1) / 2) with
          | nil => simp [IsCanonical]
          | cons d rest => rw [hlst] at hsub; exact hsub
        · simp only [h4, ↓reduceIte]
          have hsub := ih ((m + 1 + 1) / 2) (by omega)
          cases hlst : nafEncode ((m + 1 + 1) / 2) with
          | nil => simp [IsCanonical]
          | cons d rest => rw [hlst] at hsub; exact hsub

private theorem isNAF_tail {d : ℤ} {ds : List ℤ} (h : IsNAF (d :: ds)) : IsNAF ds := by
  cases ds with
  | nil => trivial
  | cons d2 rest => exact h.2.2

private theorem isCanonical_tail {d : ℤ} {ds : List ℤ} (h : IsCanonical (d :: ds)) :
    IsCanonical ds := by
  cases ds with
  | nil => trivial
  | cons d2 rest => exact h

private theorem naf_head_signedBit {d : ℤ} {ds : List ℤ} (h : IsNAF (d :: ds)) :
    IsSignedBit d := by
  cases ds with
  | nil => exact h
  | cons d2 rest => exact h.1

private theorem naf_canonical_eval_zero_iff :
    ∀ l : List ℤ, IsNAF l → IsCanonical l → (evalBits l = 0 ↔ l = []) := by
  intro l
  induction l with
  | nil => intro _ _; simp [evalBits]
  | cons d ds ih =>
    intro hnaf hcan
    constructor
    · intro hev
      have hsb := naf_head_signedBit hnaf
      have hd0 : d = 0 := by
        unfold evalBits at hev
        rcases hsb with rfl | rfl | rfl <;> omega
      subst hd0
      unfold evalBits at hev
      have hds0 : evalBits ds = 0 := by omega
      have hds_nil : ds = [] := (ih (isNAF_tail hnaf) (isCanonical_tail hcan)).mp hds0
      subst hds_nil
      exact absurd rfl hcan
    · intro h; cases h

/-- **Reitwiesner (1960) NAF Uniqueness Theorem**:
    any two canonical Non-Adjacent Forms evaluating to the same integer are IDENTICAL (`l1 = l2`). -/
theorem naf_unique :
    ∀ l1 l2 : List ℤ, IsNAF l1 → IsCanonical l1 → IsNAF l2 → IsCanonical l2 →
      evalBits l1 = evalBits l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ hnaf2 hcan2 hev
    exact ((naf_canonical_eval_zero_iff l2 hnaf2 hcan2).mp hev.symm).symm
  | cons d1 ds1 ih =>
    intro l2 hnaf1 hcan1 hnaf2 hcan2 hev
    cases l2 with
    | nil =>
      exact (naf_canonical_eval_zero_iff (d1 :: ds1) hnaf1 hcan1).mp hev
    | cons d2 ds2 =>
      have hsb1 := naf_head_signedBit hnaf1
      have hsb2 := naf_head_signedBit hnaf2
      have hdeq : d1 = d2 := by
        unfold evalBits at hev
        -- First check parity: d1 ≡ d2 (mod 2)
        rcases hsb1 with rfl | rfl | rfl <;> rcases hsb2 with rfl | rfl | rfl
        · rfl
        · omega
        · -- d1 = -1, d2 = 1 -> next digits in BOTH ds1 and ds2 must be 0 (or empty), so evalBits ds1, ds2 are EVEN!
          have heven1 : 2 ∣ evalBits ds1 := by
            cases ds1 with
            | nil => simp [evalBits]
            | cons a r =>
              rcases hnaf1.2.1 with h0 | h0
              · omega
              · subst h0; simp [evalBits]
          have heven2 : 2 ∣ evalBits ds2 := by
            cases ds2 with
            | nil => simp [evalBits]
            | cons a r =>
              rcases hnaf2.2.1 with h0 | h0
              · omega
              · subst h0; simp [evalBits]
          rcases heven1 with ⟨q1, hq1⟩
          rcases heven2 with ⟨q2, hq2⟩
          omega
        · omega
        · rfl
        · omega
        · -- d1 = 1, d2 = -1 -> symmetric contradiction mod 4!
          have heven1 : 2 ∣ evalBits ds1 := by
            cases ds1 with
            | nil => simp [evalBits]
            | cons a r =>
              rcases hnaf1.2.1 with h0 | h0
              · omega
              · subst h0; simp [evalBits]
          have heven2 : 2 ∣ evalBits ds2 := by
            cases ds2 with
            | nil => simp [evalBits]
            | cons a r =>
              rcases hnaf2.2.1 with h0 | h0
              · omega
              · subst h0; simp [evalBits]
          rcases heven1 with ⟨q1, hq1⟩
          rcases heven2 with ⟨q2, hq2⟩
          omega
        · omega
        · rfl
      subst hdeq
      have htail : evalBits ds1 = evalBits ds2 := by
        unfold evalBits at hev; omega
      have hds_eq := ih ds2 (isNAF_tail hnaf1) (isCanonical_tail hcan1)
        (isNAF_tail hnaf2) (isCanonical_tail hcan2) htail
      rw [hds_eq]

/-- **NAF Exact Hamming-Weight Density Bound**:
    any NAF list of length `L` has at most `(L + 1) / 2` nonzero digits (`2 * hammingWeight l ≤ L + 1`). -/
theorem naf_hammingWeight_bound :
    ∀ l : List ℤ, IsNAF l → 2 * hammingWeight l ≤ l.length + 1 := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    match l with
    | [] => intro _; simp [hammingWeight]
    | [d] =>
      intro _
      rw [← hlen]
      simp only [hammingWeight, List.length_singleton]
      split_ifs <;> omega
    | d1 :: d2 :: rest =>
      intro hnaf
      rw [← hlen]
      rcases hnaf with ⟨_, hzero, hrest⟩
      rcases hzero with rfl | rfl
      · have h1 := ih (d2 :: rest).length (by simp [← hlen]) (d2 :: rest) rfl hrest
        simp only [hammingWeight, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, List.length_cons] at h1 ⊢
        omega
      · have h2 := ih rest.length (by simp [← hlen]) rest rfl (isNAF_tail hrest)
        simp only [hammingWeight, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, List.length_cons]
        split_ifs <;> omega

/-- Generalized `w`-NAF spacing invariant (`w ≥ 1`): whenever a digit `d` is nonzero, the next
    `w - 1` digits (if present) are all `0`. -/
def IsWNAF (w : ℕ) : List ℤ → Prop
  | [] => True
  | d :: rest => (d ≠ 0 → ∀ x ∈ rest.take (w - 1), x = 0) ∧ IsWNAF w rest

private theorem isWNAF_drop (w : ℕ) : ∀ (k : ℕ) (l : List ℤ), IsWNAF w l → IsWNAF w (l.drop k) := by
  intro k
  induction k with
  | zero => intro l h; simpa using h
  | succ m ih =>
    intro l h
    cases l with
    | nil => simp [IsWNAF]
    | cons d rest =>
      simp only [List.drop_succ_cons]
      exact ih rest h.2

private theorem hammingWeight_append (l1 l2 : List ℤ) :
    hammingWeight (l1 ++ l2) = hammingWeight l1 + hammingWeight l2 := by
  induction l1 with
  | nil => simp [hammingWeight]
  | cons d rest ih =>
    simp only [List.cons_append, hammingWeight, ih]
    omega

private theorem hammingWeight_eq_zero_of_all_zero (l : List ℤ) (h : ∀ x ∈ l, x = 0) :
    hammingWeight l = 0 := by
  induction l with
  | nil => rfl
  | cons d rest ih =>
    have hd : d = 0 := h d (by simp)
    have hr : ∀ x ∈ rest, x = 0 := fun x hx => h x (by simp [hx])
    simp [hammingWeight, hd, ih hr]

/-- **Windowed `w`-NAF Optimal Hamming-Weight Density Bound**:
    for any `w ≥ 1` and any valid `w`-NAF digit list `l`, `w * hammingWeight l ≤ l.length + w - 1`. -/
theorem wnaf_hammingWeight_bound (w : ℕ) (hw : 1 ≤ w) :
    ∀ l : List ℤ, IsWNAF w l → w * hammingWeight l ≤ l.length + w - 1 := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases l with
    | nil =>
      intro _
      rw [← hlen]
      simp [hammingWeight]
    | cons d rest =>
      intro hwnaf
      rw [← hlen]
      rcases hwnaf with ⟨hgap, hrest⟩
      by_cases hd0 : d = 0
      · subst hd0
        simp only [hammingWeight, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, List.length_cons]
        have h1 := ih rest.length (by simp [← hlen]) rest rfl hrest
        omega
      · have hsplit : rest = rest.take (w - 1) ++ rest.drop (w - 1) := (List.take_append_drop _ _).symm
        have hw_take : hammingWeight (rest.take (w - 1)) = 0 :=
          hammingWeight_eq_zero_of_all_zero _ (hgap hd0)
        have hwt : hammingWeight rest = hammingWeight (rest.drop (w - 1)) := by
          conv_lhs => rw [hsplit]
          rw [hammingWeight_append, hw_take, zero_add]
        have hdrop_wnaf : IsWNAF w (rest.drop (w - 1)) := isWNAF_drop w (w - 1) rest hrest
        have hdrop_len : (rest.drop (w - 1)).length < n := by
          rw [List.length_drop]
          simp only [List.length_cons] at hlen
          omega
        have hsub := ih (rest.drop (w - 1)).length hdrop_len (rest.drop (w - 1)) rfl hdrop_wnaf
        rw [List.length_drop] at hsub
        have hite : (if d ≠ 0 then 1 else 0) = 1 := by simp [hd0]
        simp only [hammingWeight, hite, hwt, List.length_cons]
        by_cases hle : w - 1 ≤ rest.length
        · have hmul : w * (1 + hammingWeight (rest.drop (w - 1))) =
              w + w * hammingWeight (rest.drop (w - 1)) := by ring
          rw [hmul]
          omega
        · have hdrop_nil : rest.drop (w - 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdrop_nil]
          simp only [hammingWeight, add_zero, mul_one]
          omega

/-! ## Section 2: Solinas (2001) Joint Sparse Form (`JSF`) & Simultaneous Dual-Scalar Evaluation -/

/-- Joint Hamming weight: number of columns `(d1, d2) ≠ (0, 0)` (each requiring 1 EC addition). -/
def jointWeight : List (ℤ × ℤ) → ℕ
  | [] => 0
  | c :: cs => (if c ≠ (0, 0) then 1 else 0) + jointWeight cs

/-- Solinas (2001) Joint Sparse Form (`JSF`) window-3 sparsity condition:
    among every 3 consecutive columns `(c1, c2, c3)`, at least one column is `(0, 0)`. -/
def IsJSFSparse : List (ℤ × ℤ) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | c1 :: c2 :: c3 :: rest =>
      (c1 = (0, 0) ∨ c2 = (0, 0) ∨ c3 = (0, 0)) ∧ IsJSFSparse (c2 :: c3 :: rest)

private theorem isJSFSparse_tail {c : ℤ × ℤ} {cs : List (ℤ × ℤ)} (h : IsJSFSparse (c :: cs)) :
    IsJSFSparse cs := by
  cases cs with
  | nil => trivial
  | cons c2 r =>
    cases r with
    | nil => trivial
    | cons c3 r2 => exact h.2

/-- **Solinas (2001) JSF Exact Joint-Weight Bound**:
    any JSF-sparse dual-scalar representation of length `L` has at most `(2 L + 2) / 3`
    nonzero columns (`3 * jointWeight l ≤ 2 * l.length + 2`). -/
theorem jsf_jointWeight_bound :
    ∀ l : List (ℤ × ℤ), IsJSFSparse l → 3 * jointWeight l ≤ 2 * l.length + 2 := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    match l with
    | [] => intro _; simp [jointWeight]
    | [c1] =>
      intro _
      rw [← hlen]
      simp only [jointWeight, List.length_singleton]
      split_ifs <;> omega
    | [c1, c2] =>
      intro _
      rw [← hlen]
      simp only [jointWeight, List.length_cons, List.length_nil]
      split_ifs <;> omega
    | c1 :: c2 :: c3 :: rest =>
      intro hjsf
      rw [← hlen]
      rcases hjsf with ⟨hzero3, h23⟩
      have hrest_jsf : IsJSFSparse rest := isJSFSparse_tail (isJSFSparse_tail h23)
      have hsub := ih rest.length (by simp [← hlen]; omega) rest rfl hrest_jsf
      simp only [jointWeight, List.length_cons]
      rcases hzero3 with rfl | rfl | rfl
      · simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        split_ifs <;> omega
      · simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        split_ifs <;> omega
      · simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        split_ifs <;> omega

/-- Simultaneous double-and-add dual-scalar evaluator (`[k1]P + [k2]Q` using single doubling chain). -/
def ecJointEval {G : Type*} [AddCommGroup G] : List (ℤ × ℤ) → G → G → G
  | [], _, _ => 0
  | (d1, d2) :: rest, P, Q => (d1 • P + d2 • Q) + (2 : ℤ) • ecJointEval rest P Q

/-- **Simultaneous Dual-Scalar Evaluation Correctness**:
    `ecJointEval l P Q = evalBits (l.map Prod.fst) • P + evalBits (l.map Prod.snd) • Q`. -/
theorem ecJointEval_correct {G : Type*} [AddCommGroup G] (l : List (ℤ × ℤ)) (P Q : G) :
    ecJointEval l P Q =
      evalBits (l.map Prod.fst) • P + evalBits (l.map Prod.snd) • Q := by
  induction l with
  | nil => simp [ecJointEval, evalBits]
  | cons c rest ih =>
    rcases c with ⟨d1, d2⟩
    simp only [ecJointEval, List.map_cons, evalBits, ih, smul_add, add_zsmul, mul_zsmul]
    abel

/-! ## Section 3: Gallant-Lambert-Vanstone (`GLV`, CRYPTO 2001) `j = 0` 2D Babai Lattice Decomposition -/

/-- Nearest-integer rounding division `round(num / den) = ⌊(2 * num + den) / (2 * den)⌋`. -/
def roundDiv (num den : ℤ) : ℤ := (2 * num + den) / (2 * den)

/-- **Exact Nearest-Integer Rounding Error Bound (`≤ 1 / 2` in `ℚ`)**:
    for every `num : ℤ` and `den > 0`, `|(num : ℚ) / den - roundDiv num den| ≤ 1 / 2`. -/
theorem roundDiv_error_le_half (num den : ℤ) (hden : 0 < den) :
    |((num : ℚ) / (den : ℚ)) - (roundDiv num den : ℚ)| ≤ 1 / 2 := by
  unfold roundDiv
  have h2d : 0 < 2 * den := by omega
  have hdiv : (2 * den) * ((2 * num + den) / (2 * den)) + (2 * num + den) % (2 * den) =
      2 * num + den := Int.mul_ediv_add_emod (2 * num + den) (2 * den)
  have hmod_nn : 0 ≤ (2 * num + den) % (2 * den) := Int.emod_nonneg _ (ne_of_gt h2d)
  have hmod_lt : (2 * num + den) % (2 * den) < 2 * den := Int.emod_lt_of_pos _ h2d
  set q := (2 * num + den) / (2 * den)
  have hlo : -den ≤ 2 * num - 2 * den * q := by omega
  have hhi : 2 * num - 2 * den * q ≤ den := by omega
  have hdenQ : (0 : ℚ) < (den : ℚ) := Int.cast_pos.mpr hden
  have hloQ : -(den : ℚ) ≤ 2 * (num : ℚ) - 2 * (den : ℚ) * (q : ℚ) := by exact_mod_cast hlo
  have hhiQ : 2 * (num : ℚ) - 2 * (den : ℚ) * (q : ℚ) ≤ (den : ℚ) := by exact_mod_cast hhi
  rw [abs_le]
  have hrew : (num : ℚ) / (den : ℚ) - (q : ℚ) =
      (2 * (num : ℚ) - 2 * (den : ℚ) * (q : ℚ)) / (2 * (den : ℚ)) := by
    field_simp [ne_of_gt hdenQ]
  rw [hrew]
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

/-- GLV 2D Babai nearest-plane scalar decomposition `(k1, k2)` of scalar `k` with respect to
    reduced lattice basis `v1 = (a1, b1)`, `v2 = (a2, b2)` of determinant `r`. -/
def glvDecomp (a1 b1 a2 b2 r k : ℤ) : ℤ × ℤ :=
  let c1 := roundDiv (b2 * k) r
  let c2 := roundDiv (-b1 * k) r
  (k - c1 * a1 - c2 * a2, -c1 * b1 - c2 * b2)

/-- **GLV Babai Exact Modular Congruence**:
    if `r ∣ (a1 + b1 * λ)` and `r ∣ (a2 + b2 * λ)`, then `(k1, k2) = glvDecomp a1 b1 a2 b2 r k`
    satisfies `k1 + k2 * λ ≡ k [ZMOD r]` unconditionally! -/
theorem glv_babai_congruence (a1 b1 a2 b2 r lam k : ℤ)
    (hv1 : r ∣ a1 + b1 * lam) (hv2 : r ∣ a2 + b2 * lam) :
    let d := glvDecomp a1 b1 a2 b2 r k
    d.1 + d.2 * lam ≡ k [ZMOD r] := by
  dsimp only [glvDecomp]
  rw [Int.modEq_iff_dvd]
  set c1 := roundDiv (b2 * k) r
  set c2 := roundDiv (-b1 * k) r
  have hrew : k - (k - c1 * a1 - c2 * a2 + (-c1 * b1 - c2 * b2) * lam) =
      c1 * (a1 + b1 * lam) + c2 * (a2 + b2 * lam) := by ring
  rw [hrew]
  exact dvd_add (dvd_mul_of_dvd_right hv1 c1) (dvd_mul_of_dvd_right hv2 c2)

/-- **GLV Babai Exact `L1` Norm Bounds (Gallant-Lambert-Vanstone, CRYPTO 2001)**:
    when `det = a1 * b2 - b1 * a2 = r > 0`, the decomposed scalars `(k1, k2)` satisfy
    `|(k1 : ℚ)| ≤ (|a1| + |a2|) / 2` AND `|(k2 : ℚ)| ≤ (|b1| + |b2|) / 2`! -/
theorem glv_babai_norm_bounds (a1 b1 a2 b2 r k : ℤ)
    (hr : 0 < r) (hdet : a1 * b2 - b1 * a2 = r) :
    let d := glvDecomp a1 b1 a2 b2 r k
    |(d.1 : ℚ)| ≤ (|(a1 : ℚ)| + |(a2 : ℚ)|) / 2 ∧
    |(d.2 : ℚ)| ≤ (|(b1 : ℚ)| + |(b2 : ℚ)|) / 2 := by
  dsimp only [glvDecomp]
  set c1 := roundDiv (b2 * k) r
  set c2 := roundDiv (-b1 * k) r
  set e1 : ℚ := ((b2 * k : ℤ) : ℚ) / (r : ℚ) - (c1 : ℚ)
  set e2 : ℚ := ((-b1 * k : ℤ) : ℚ) / (r : ℚ) - (c2 : ℚ)
  have he1 : |e1| ≤ 1 / 2 := roundDiv_error_le_half (b2 * k) r hr
  have he2 : |e2| ≤ 1 / 2 := roundDiv_error_le_half (-b1 * k) r hr
  have hrQ : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hr)
  have hdetQ : (a1 : ℚ) * (b2 : ℚ) - (b1 : ℚ) * (a2 : ℚ) = (r : ℚ) := by exact_mod_cast hdet
  have hk1_eq : ((k - c1 * a1 - c2 * a2 : ℤ) : ℚ) = e1 * (a1 : ℚ) + e2 * (a2 : ℚ) := by
    dsimp only [e1, e2]
    push_cast
    field_simp [hrQ]
    linear_combination -(k : ℚ) * hdetQ
  have hk2_eq : ((-c1 * b1 - c2 * b2 : ℤ) : ℚ) = e1 * (b1 : ℚ) + e2 * (b2 : ℚ) := by
    dsimp only [e1, e2]
    push_cast
    field_simp [hrQ]
    ring
  constructor
  · rw [hk1_eq]
    calc |e1 * (a1 : ℚ) + e2 * (a2 : ℚ)|
      ≤ |e1 * (a1 : ℚ)| + |e2 * (a2 : ℚ)| := abs_add_le _ _
    _ = |e1| * |(a1 : ℚ)| + |e2| * |(a2 : ℚ)| := by rw [abs_mul, abs_mul]
    _ ≤ (1 / 2) * |(a1 : ℚ)| + (1 / 2) * |(a2 : ℚ)| :=
        add_le_add (mul_le_mul_of_nonneg_right he1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right he2 (abs_nonneg _))
    _ = (|(a1 : ℚ)| + |(a2 : ℚ)|) / 2 := by ring
  · rw [hk2_eq]
    calc |e1 * (b1 : ℚ) + e2 * (b2 : ℚ)|
      ≤ |e1 * (b1 : ℚ)| + |e2 * (b2 : ℚ)| := abs_add_le _ _
    _ = |e1| * |(b1 : ℚ)| + |e2| * |(b2 : ℚ)| := by rw [abs_mul, abs_mul]
    _ ≤ (1 / 2) * |(b1 : ℚ)| + (1 / 2) * |(b2 : ℚ)| :=
        add_le_add (mul_le_mul_of_nonneg_right he1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right he2 (abs_nonneg _))
    _ = (|(b1 : ℚ)| + |(b2 : ℚ)|) / 2 := by ring

/-- **End-to-End `j = 0` GLV + Simultaneous Dual-Scalar Multiplication Theorem**:
    on any elliptic curve group `G` of order `r` (`r • P = 0`) with `j = 0` CM endomorphism
    `φ(P) = λ • P`, if `k1 + k2 * λ ≡ k [ZMOD r]` (as guaranteed by `glv_babai_congruence`)
    and `l` is ANY joint signed-digit encoding (e.g. Solinas JSF) of `(k1, k2)`, then
    `ecJointEval l P (φ P) = k • P` identically! -/
theorem glv_joint_eval_eq_scalar_mul {G : Type*} [AddCommGroup G]
    (r : ℤ) (P : G) (hord : r • P = 0)
    (φ : G →+ G) (lam : ℤ) (hφ : φ P = lam • P)
    (k k1 k2 : ℤ) (hcongr : k1 + k2 * lam ≡ k [ZMOD r])
    (l : List (ℤ × ℤ))
    (hl1 : evalBits (l.map Prod.fst) = k1)
    (hl2 : evalBits (l.map Prod.snd) = k2) :
    ecJointEval l P (φ P) = k • P := by
  rw [ecJointEval_correct, hl1, hl2, hφ]
  rw [Int.modEq_iff_dvd] at hcongr
  rcases hcongr with ⟨q, hq⟩
  have hkeq : k = k1 + k2 * lam + q * r := by linarith
  rw [hkeq, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, hord, smul_zero, add_zero]

end SignedDigitAndGLV
