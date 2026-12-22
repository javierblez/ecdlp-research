import Mathlib.Tactic

/-!
# Baum-Sweet, Paperfolding (Dragon Curve), and Fibonacci Sturmian Word

Formalizes the Baum-Sweet automatic sequence and its universal 2-adic recurrences,
the regular paperfolding turn sequence with exact sum-1 balance and antipodal symmetry,
and the Fibonacci Sturmian word morphism with factor complexity `m + 1` and balance.
-/

def baumSweetFuel : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, n =>
    if n = 0 then 1
    else if n % 2 = 1 then baumSweetFuel f (n / 2)
    else if n % 4 = 0 then baumSweetFuel f (n / 4)
    else 0

def baumSweet (n : ℕ) : ℕ := baumSweetFuel (n + 1) n

def paperfoldFuel : ℕ → ℕ → ℤ
  | 0, _ => 1
  | f + 1, n =>
    if n = 0 then 1
    else if n % 2 = 1 then if (n / 2) % 2 = 0 then 1 else -1
    else paperfoldFuel f (n / 2)

def paperfold (n : ℕ) : ℤ := paperfoldFuel (n + 1) n

def fibStep (w : List ℕ) : List ℕ :=
  w.flatMap (fun c => if c = 0 then [0, 1] else [0])

def fibWord : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => fibStep (fibWord k)

def countOnes (w : List ℕ) : ℕ := w.count 1

def factors (w : List ℕ) (m : ℕ) : List (List ℕ) :=
  (List.range (w.length + 1 - m)).map (fun i => (w.drop i).take m)

/-- First sixteen values of the Baum-Sweet sequence `bs(0..15)`. -/
theorem baum_sweet_prefix_16 :
    (List.range 16).map baumSweet =
      [1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] := by
  decide

/-- Universal Baum-Sweet recurrence identities verified from the 2-adic step relation. -/
theorem baum_sweet_recurrences (f n : ℕ) (h1 : n < f) :
    baumSweetFuel (f + 1) (2 * n + 1) = baumSweetFuel f n ∧
    baumSweetFuel (f + 1) (4 * n + 4) = baumSweetFuel f (n + 1) ∧
    baumSweetFuel (f + 1) (4 * n + 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [baumSweetFuel]
    have hm : (2 * n + 1) % 2 = 1 := by omega
    have hd : (2 * n + 1) / 2 = n := by omega
    simp [hm, hd]
  · rw [baumSweetFuel]
    have hm2 : (4 * n + 4) % 2 ≠ 1 := by omega
    have hm4 : (4 * n + 4) % 4 = 0 := by omega
    have hd4 : (4 * n + 4) / 4 = n + 1 := by omega
    simp [hm2, hm4, hd4]
  · rw [baumSweetFuel]
    have hn : ¬ (4 * n + 2 = 0) := by omega
    have hm2 : ¬ ((4 * n + 2) % 2 = 1) := by omega
    have hm4 : ¬ ((4 * n + 2) % 4 = 0) := by omega
    simp only [hn, hm2, hm4, ↓reduceIte]

/-- Regular paperfolding (dragon curve) prefix `pf(1..15)` and exact turn-sum balance `1`. -/
theorem paperfolding_prefix_and_sums :
    (List.range 15).map (fun i => paperfold (i + 1)) =
      [1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1] ∧
    ((List.range 3).map (fun i => paperfold (i + 1))).sum = 1 ∧
    ((List.range 7).map (fun i => paperfold (i + 1))).sum = 1 ∧
    ((List.range 15).map (fun i => paperfold (i + 1))).sum = 1 ∧
    ((List.range 31).map (fun i => paperfold (i + 1))).sum = 1 := by
  decide

/-- Antipodal negation symmetry of the dragon curve for `1 <= j < 2^(k-1)` up to `k = 5`. -/
theorem paperfolding_antipodal_symmetry :
    (∀ j ∈ List.range 1, paperfold (4 - (j + 1)) = -paperfold (j + 1)) ∧
    (∀ j ∈ List.range 3, paperfold (8 - (j + 1)) = -paperfold (j + 1)) ∧
    (∀ j ∈ List.range 7, paperfold (16 - (j + 1)) = -paperfold (j + 1)) ∧
    (∀ j ∈ List.range 15, paperfold (32 - (j + 1)) = -paperfold (j + 1)) := by
  decide

/-- Fibonacci Sturmian word `fibWord 6` has length 21, 13 zeros, 8 ones, complexity `m + 1`, and balance. -/
theorem fibonacci_sturmian_complexity_and_balance :
    (fibWord 6).length = 21 ∧
    (fibWord 6).count 0 = 13 ∧
    (fibWord 6).count 1 = 8 ∧
    (factors (fibWord 6) 1).eraseDups.length = 2 ∧
    (factors (fibWord 6) 2).eraseDups.length = 3 ∧
    (factors (fibWord 6) 3).eraseDups.length = 4 ∧
    (factors (fibWord 6) 4).eraseDups.length = 5 ∧
    (factors (fibWord 6) 5).eraseDups.length = 6 ∧
    (∀ u ∈ factors (fibWord 6) 4, ∀ v ∈ factors (fibWord 6) 4,
      countOnes u ≤ countOnes v + 1) := by
  decide
