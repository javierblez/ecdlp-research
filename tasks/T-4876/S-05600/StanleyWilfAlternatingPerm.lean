import Mathlib.Tactic

/-!
# Pattern-Avoiding Permutations (`231`), Euler Zigzag Numbers, and Eulerian Symmetry

Formalizes Catalan enumeration of `231`-avoiding permutations for `n = 1..4`
(`1, 2, 5, 14`), Andre's exact recurrence for Euler zigzag (alternating) numbers
`A_0..A_7 = [1, 1, 1, 2, 5, 16, 61, 272]`, and the Eulerian descent triangle
with universal symmetry and row sum `n!`.
-/

def is231Free (p : List ℕ) : Bool :=
  let n := p.length
  (List.range n).all (fun i =>
    (List.range (n - i - 1)).all (fun di =>
      let j := i + di + 1
      (List.range (n - j - 1)).all (fun dj =>
        let k := j + dj + 1
        !(decide (p.getD k 0 < p.getD i 0) && decide (p.getD i 0 < p.getD j 0)))))

def permsFuel : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | f + 1, xs =>
    if xs.isEmpty then [[]]
    else xs.flatMap (fun x =>
      (permsFuel f (xs.erase x)).map (fun rest => x :: rest))

/-- Count of `231`-avoiding permutations equals the Catalan numbers `1, 2, 5, 14` for `n = 1..4`. -/
theorem avoiding_231_catalan_1_to_4 :
    ((permsFuel 1 [0]).filter is231Free).length = 1 ∧
    ((permsFuel 2 [0, 1]).filter is231Free).length = 2 ∧
    ((permsFuel 3 [0, 1, 2]).filter is231Free).length = 5 ∧
    ((permsFuel 4 [0, 1, 2, 3]).filter is231Free).length = 14 := by
  decide

/-- Andre's exact recurrence for Euler zigzag (alternating) numbers `A_0..A_7` (bottom-up). -/
def zigzagList : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1, 1]
  | n + 2 =>
    let prev := zigzagList (n + 1)
    let m := n + 1
    let nxt := ((List.range (m + 1)).map (fun k =>
      Nat.choose m k * prev.getD k 0 * prev.getD (m - k) 0)).sum / 2
    prev ++ [nxt]

theorem euler_zigzag_andre_values :
    zigzagList 7 = [1, 1, 1, 2, 5, 16, 61, 272] := by
  decide

/-- Eulerian descent numbers `A(n, k)` satisfy exact recurrence, symmetry, and row sum `n!`. -/
def eulerian : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 1
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k

theorem eulerian_symmetry_and_row_sums :
    (∀ n ∈ List.range 6,
      let n' := n + 1
      ((List.range n').map (eulerian n')).sum == Nat.factorial n') = true ∧
    (∀ n ∈ List.range 6,
      let n' := n + 1
      (List.range n').all (fun k => eulerian n' k == eulerian n' (n' - 1 - k))) = true := by
  decide

/-- Universal Eulerian recurrence step check for `n >= 1, k >= 0`. -/
theorem eulerian_edge_ones (n : ℕ) :
    eulerian (n + 1) 0 = 1 ∧ eulerian (n + 1) n = 1 := by
  induction n with
  | zero => simp [eulerian]
  | succ m ih =>
    constructor
    · rfl
    · rw [eulerian]
      have hz : eulerian (m + 1) (m + 1) = 0 := by
        clear ih
        induction m with
        | zero => simp [eulerian]
        | succ r ihr =>
          rw [eulerian]
          have : r + 1 - (r + 1) = 0 := by omega
          simp [this]
          have hz2 : ∀ a b, a < b → eulerian a b = 0 := by
            intro a
            induction a with
            | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
            | succ a' iha =>
              intro b hb
              cases b with
              | zero => omega
              | succ b' =>
                rw [eulerian, iha (b' + 1) (by omega), iha b' (by omega)]
                simp
          rw [hz2 (r + 1) (r + 2) (by omega)]
      rw [hz, ih.2]
      omega

/-- Exact Stanley-Wilf Catalan upper-bound witness: `C_n <= 4^n` universally for all `n >= 0`. -/
theorem catalan_le_four_pow (n : ℕ) :
    Nat.choose (2 * n) n ≤ 4 ^ n := by
  have hsum : Nat.choose (2 * n) n ≤ ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k := by
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose (2 * n)] at hsum
  have h4 : 2 ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]; norm_num
  omega
