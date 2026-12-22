import Mathlib.Tactic

/-!
# Recaman, Van Eck, Ulam `U(1, 2)`, and Mian-Chowla Greedy Sidon Sequences

Formalizes the exact prefixes of Recaman's sequence (`n = 0..15`), Van Eck's
backward-distance sequence (`n = 0..15`), Ulam's unique-sum sequence `U(1, 2)`
(`12` terms), and the Mian-Chowla greedy Sidon sequence (`7` terms), proving
strictly distinct pairwise sums.
-/

def recamanFuel : ℕ → List ℕ → ℕ → List ℕ
  | 0, rev, _ => rev.reverse
  | f + 1, rev, n =>
    match rev with
    | [] => []
    | last :: _ =>
      let nxt := if last > n && !(rev.contains (last - n)) then last - n else last + n
      recamanFuel f (nxt :: rev) (n + 1)

/-- Recaman sequence prefix `a(0..15)`. -/
theorem recaman_prefix_16 :
    recamanFuel 15 [0] 1 =
      [0, 1, 3, 6, 2, 7, 13, 20, 12, 21, 11, 22, 10, 23, 9, 24] := by
  decide

def lastSeenDist : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | x :: xs, target, dist => if x == target then dist else lastSeenDist xs target (dist + 1)

def vanEckFuel : ℕ → List ℕ → List ℕ
  | 0, rev => rev.reverse
  | f + 1, rev =>
    match rev with
    | [] => []
    | last :: rest =>
      let nxt := lastSeenDist rest last 1
      vanEckFuel f (nxt :: rev)

/-- Van Eck sequence prefix `a(0..15)`. -/
theorem van_eck_prefix_16 :
    vanEckFuel 15 [0] =
      [0, 0, 1, 0, 2, 0, 2, 2, 1, 6, 0, 5, 0, 2, 6, 5] := by
  decide

def sumPairCount (xs : List ℕ) (target : ℕ) : ℕ :=
  (List.range xs.length).foldl (fun acc i =>
    acc + ((List.range (xs.length - i - 1)).filter (fun dj =>
      xs.getD i 0 + xs.getD (i + dj + 1) 0 == target)).length) 0

/-- First twelve Ulam numbers `U(1, 2)`: each term has exactly one pair-sum representation. -/
theorem ulam_12_unique_representations :
    let u : List ℕ := [1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28]
    (List.range 10).all (fun i =>
      let pref := u.take (i + 2)
      let nxt := u.getD (i + 2) 0
      sumPairCount pref nxt == 1) = true := by
  decide

/-- Mian-Chowla greedy Sidon prefix `[1, 2, 4, 8, 13, 21, 31]` has all 28 pairwise sums distinct. -/
theorem mian_chowla_sidon_prefix_7 :
    let mc : List ℕ := [1, 2, 4, 8, 13, 21, 31]
    let sums := (List.range mc.length).flatMap (fun i =>
      (List.range (mc.length - i)).map (fun d => mc.getD i 0 + mc.getD (i + d) 0))
    sums.length = 28 ∧ sums.Nodup := by
  decide

/-- Universal Recaman step parity: every step changes parity identically to `n`. -/
theorem recaman_step_parity (last n : ℕ) :
    (last > n → ((last - n) + last + n) % 2 = 0) ∧
    ((last + n) + last + n) % 2 = 0 := by
  refine ⟨fun h => by omega, by omega⟩
