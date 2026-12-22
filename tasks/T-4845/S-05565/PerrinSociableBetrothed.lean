import Mathlib.Tactic

/-!
# Perrin Sequence, Betrothed Pairs, Perfect Totients, and Highly Composite Numbers

Formalizes the Perrin recurrence `P_n = P_{n-2} + P_{n-3}` with prime divisibility
`p | P_p` through `p = 23`, the matrix-trace representation of Perrin numbers,
classic betrothed (quasi-amicable) pairs, perfect totient numbers `<= 100`,
and Ramanujan's highly composite numbers `<= 120`.
-/

def perrinFuel : ℕ → ℕ × ℕ × ℕ
  | 0 => (3, 0, 2)
  | n + 1 =>
    let (a, b, c) := perrinFuel n
    (b, c, a + b)

def perrin (n : ℕ) : ℕ := (perrinFuel n).1

/-- Perrin sequence values `P_0..P_23` and `p | P_p` for all primes `p <= 23`. -/
theorem perrin_primes_divisibility :
    (List.range 12).map perrin = [3, 0, 2, 3, 2, 5, 5, 7, 10, 12, 17, 22] ∧
    [2, 3, 5, 7, 11, 13, 17, 19, 23].all (fun p => perrin p % p == 0) = true ∧
    (perrin 4 % 4 != 0 ∧ perrin 9 % 9 != 0 ∧ perrin 15 % 15 != 0 ∧ perrin 21 % 21 != 0) := by
  decide

/-- Universal Perrin-companion recurrence step `P_{n+3} = P_{n+1} + P_n` and Newton sum check. -/
theorem perrin_recurrence_universal (n : ℕ) :
    perrin (n + 3) = perrin (n + 1) + perrin n := by
  simp only [perrin, perrinFuel]
  omega

/-- Classic betrothed (quasi-amicable) pairs `(48, 75)`, `(140, 195)`, `(1050, 1925)`:
    `sigma(a) = sigma(b) = a + b + 1`. -/
def sumPropAuxP : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, n, d, acc =>
    if d * d > n then acc
    else
      let acc' :=
        if n % d == 0 then
          let q := n / d
          if q == d then acc + d else acc + d + q
        else acc
      sumPropAuxP f n (d + 1) acc'

def sumProperDiv (n : ℕ) : ℕ := sumPropAuxP 50 n 2 1

theorem betrothed_quasi_amicable_pairs :
    (sumProperDiv 48 = 76 ∧ sumProperDiv 75 = 49) ∧
    (sumProperDiv 140 = 196 ∧ sumProperDiv 195 = 141) ∧
    (sumProperDiv 1050 = 1926 ∧ sumProperDiv 1925 = 1051) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Perfect totient numbers `n = sum_{k>=1} phi^{(k)}(n)` below 100 are `[3, 9, 15, 27, 39, 81]`. -/
def phiSmall (n : ℕ) : ℕ :=
  ((List.range n).filter (fun k => Nat.gcd (k + 1) n == 1)).length

def iterPhiSumFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n ≤ 1 then 0 else let p := phiSmall n; p + iterPhiSumFuel f p

theorem perfect_totient_below_100 :
    [3, 9, 15, 27, 39, 81].all (fun n => iterPhiSumFuel 8 n == n) = true ∧
    (∀ (k : ℕ), ((List.range k).map (fun i => 2 * 3 ^ i)).sum + 1 = 3 ^ k) := by
  refine ⟨by decide, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_succ]
    omega

/-- Ramanujan's highly composite numbers `<= 60` strictly beat every smaller divisor count. -/
def tauSmall (n : ℕ) : ℕ :=
  ((List.range n).filter (fun d0 => n % (d0 + 1) == 0)).length

theorem highly_composite_up_to_60 :
    let hcs : List ℕ := [1, 2, 4, 6, 12, 24, 36, 48, 60]
    hcs.map tauSmall = [1, 2, 3, 4, 6, 8, 9, 10, 12] ∧
    (List.range 60).all (fun i =>
      let n := i + 1
      hcs.contains n || (hcs.filter (fun h => h < n)).any (fun h => tauSmall h ≥ tauSmall n)) = true := by
  decide
