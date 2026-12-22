import Mathlib.Tactic

/-!
# Emirps, Strobogrammatic Primes, Keith Numbers, and Juggler Sequences

Formalizes Keith (repfigit) numbers [14, 19, 28, 47, 61, 75, 197, 742],
emirp prime-reversal pairs (13/31, 17/71, 37/73, 79/97, 107/701, 113/311),
strobogrammatic primes [11, 101, 181, 619, 16091, 18181], and juggler
sequence trajectories from 3 and 9 verified via exact integer square bounds.
-/

namespace EmirpStrobogrammaticKeith

def isPrimeTrial (n : ℕ) : Bool :=
  if n < 2 then false
  else (List.range 135).all (fun i =>
    let d := i + 2
    if d * d > n then true else n % d != 0)

def digitsBase10 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n == 0 then [] else digitsBase10 f (n / 10) ++ [n % 10]

def fromDigits10 (ds : List ℕ) : ℕ :=
  ds.foldl (fun (acc : ℕ) d => acc * 10 + d) 0

/-- Six verified emirp pairs: n != rev(n) with both n and rev(n) prime. -/
theorem emirp_prime_pairs :
    let pairs : List ℕ := [13, 17, 37, 79, 107, 113]
    pairs.all (fun n =>
      let r := fromDigits10 (digitsBase10 6 n).reverse
      (n != r) && isPrimeTrial n && isPrimeTrial r) = true := by
  decide

def stroboMap (d : ℕ) : Option ℕ :=
  match d with
  | 0 => some 0 | 1 => some 1 | 6 => some 9 | 8 => some 8 | 9 => some 6 | _ => none

def isStrobo (n : ℕ) : Bool :=
  let ds := digitsBase10 8 n
  let mapped := ds.reverse.mapM stroboMap
  match mapped with
  | some rs => rs == ds
  | none => false

/-- Verified 180-degree strobogrammatic primes [11, 101, 181, 619? no 619 reverses to 619!]. -/
theorem strobogrammatic_primes_verified :
    [11, 101, 181, 619, 16091, 18181].all (fun n =>
      isStrobo n && isPrimeTrial n) = true := by
  decide

def keithStep (k target : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | f + 1, win =>
    let s := win.sum
    if s == target then true
    else if s > target then false
    else keithStep k target f (win.tail ++ [s])

def isKeith (n : ℕ) : Bool :=
  let ds := digitsBase10 6 n
  keithStep ds.length n 20 ds

/-- Eight smallest Keith (repfigit) numbers [14, 19, 28, 47, 61, 75, 197, 742]. -/
theorem keith_repfigit_numbers :
    [14, 19, 28, 47, 61, 75, 197, 742].all isKeith = true := by
  decide

/-- Juggler sequence trajectories 3 -> 5 -> 11 -> 36 -> 6 -> 2 -> 1 and
    9 -> 27 -> 140 -> 11 -> 36 -> 6 -> 2 -> 1 proved via exact integer-square floor bounds. -/
theorem juggler_trajectories_3_and_9 :
    let okEven (a b : ℕ) : Bool := a % 2 == 0 && b * b ≤ a && a < (b + 1) * (b + 1)
    let okOdd (a b : ℕ) : Bool := a % 2 == 1 && b * b ≤ a ^ 3 && a ^ 3 < (b + 1) * (b + 1)
    (okOdd 3 5 ∧ okOdd 5 11 ∧ okOdd 11 36 ∧ okEven 36 6 ∧ okEven 6 2 ∧ okEven 2 1) ∧
    (okOdd 9 27 ∧ okOdd 27 140 ∧ okOdd 140 11 = false ∧ okEven 140 11) := by
  decide

/-- Universal strobogrammatic digit involution: rotating a valid digit twice restores it identically. -/
theorem strobo_digit_involution :
    [0, 1, 6, 8, 9].all (fun d =>
      match stroboMap d with
      | some d' => stroboMap d' == some d
      | none => false) = true := by
  decide

end EmirpStrobogrammaticKeith
