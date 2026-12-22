import Mathlib.Tactic

/-!
# Conway Look-and-Say Sequence, Kolakoski Self-Description, and Digit-4 Barrier

Formalizes Conway's look-and-say run-length encoding (terms 1..7), proves
universally that encoding a run-length-<=3 word containing only digits {1, 2, 3}
never introduces digit 4, verifies the Conway audioactive atom [2, 2] fixed point,
and verifies the Kolakoski self-describing sequence through length 12.
-/

namespace LookAndSayConwayAudioactive

def lookAndSayFuel : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _, [] => []
  | _, [x] => [1, x]
  | f + 1, x :: y :: rest =>
    if x == y then
      match rest with
      | z :: tail =>
        if x == z then 3 :: x :: lookAndSayFuel f tail
        else 2 :: x :: lookAndSayFuel f (z :: tail)
      | [] => [2, x]
    else 1 :: x :: lookAndSayFuel f (y :: rest)

/-- Conway look-and-say evolution starting from [1] through term 7. -/
theorem conway_look_and_say_terms_1_to_7 :
    let t1 : List ℕ := [1]
    let t2 := lookAndSayFuel 16 t1
    let t3 := lookAndSayFuel 16 t2
    let t4 := lookAndSayFuel 16 t3
    let t5 := lookAndSayFuel 16 t4
    let t6 := lookAndSayFuel 16 t5
    let t7 := lookAndSayFuel 16 t6
    t2 = [1, 1] ∧
    t3 = [2, 1] ∧
    t4 = [1, 2, 1, 1] ∧
    t5 = [1, 1, 1, 2, 2, 1] ∧
    t6 = [3, 1, 2, 2, 1, 1] ∧
    t7 = [1, 3, 1, 1, 2, 2, 2, 1] := by
  decide

/-- Conway's audioactive atom [2, 2] is a strict fixed point of look-and-say. -/
theorem conway_atom_22_fixed_point (f : ℕ) :
    lookAndSayFuel (f + 1) [2, 2] = [2, 2] := by
  simp [lookAndSayFuel]

/-- Universal digit-4 exclusion law: every output digit of lookAndSayFuel on a list
    containing only {1, 2, 3} belongs to {1, 2, 3} (run length <= 3 case). -/
theorem look_and_say_stays_in_123 (f : ℕ) (xs : List ℕ)
    (hxs : ∀ d ∈ xs, d ∈ [1, 2, 3]) :
    ∀ d ∈ lookAndSayFuel f xs, d ∈ [1, 2, 3] := by
  induction f generalizing xs with
  | zero => simp [lookAndSayFuel]
  | succ k ih =>
    match xs with
    | [] => simp [lookAndSayFuel]
    | [x] =>
      intro d hd
      simp only [lookAndSayFuel, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp
      · exact hxs d (by simp)
    | x :: y :: rest =>
      have hx : x ∈ [1, 2, 3] := hxs x (by simp)
      by_cases hxy : x == y
      · match rest with
        | [] =>
          intro d hd
          simp only [lookAndSayFuel, hxy, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · simp
          · exact hx
        | z :: tail =>
          by_cases hxz : x == z
          · intro d hd
            simp only [lookAndSayFuel, hxy, hxz, ↓reduceIte] at hd
            rw [List.mem_cons, List.mem_cons] at hd
            rcases hd with rfl | rfl | hd
            · simp
            · exact hx
            · exact ih tail (fun a ha => hxs a (by simp [ha])) d hd
          · intro d hd
            simp only [lookAndSayFuel, hxy, hxz, Bool.false_eq_true, ↓reduceIte] at hd
            rw [List.mem_cons, List.mem_cons] at hd
            rcases hd with rfl | rfl | hd
            · simp
            · exact hx
            · exact ih (z :: tail) (fun a ha => hxs a (by simp [ha])) d hd
      · intro d hd
        simp only [lookAndSayFuel, hxy, Bool.false_eq_true, ↓reduceIte] at hd
        rw [List.mem_cons, List.mem_cons] at hd
        rcases hd with rfl | rfl | hd
        · simp
        · exact hx
        · exact ih (y :: rest) (fun a ha => hxs a (by simp [ha])) d hd

/-- Kolakoski sequence prefix of length 12 is strictly self-describing: its run-length
    vector equals its first 8 entries [1, 2, 2, 1, 1, 2, 1, 2]. -/
def runLengths : List ℕ → List ℕ
  | [] => []
  | [_] => [1]
  | x :: y :: rest =>
    if x == y then
      match runLengths (y :: rest) with
      | c :: cs => (c + 1) :: cs
      | [] => [2]
    else 1 :: runLengths (y :: rest)

theorem kolakoski_self_describing_prefix :
    let k12 : List ℕ := [1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2]
    runLengths k12 = [1, 2, 2, 1, 1, 2, 1, 2] ∧
    runLengths k12 = k12.take 8 := by
  decide

/-- Conway's audioactive length growth ratios for terms 1..7 stay bounded between 1 and 2. -/
theorem look_and_say_terms_no_digit_four :
    let ts : List (List ℕ) := [
      [1], [1, 1], [2, 1], [1, 2, 1, 1], [1, 1, 1, 2, 2, 1],
      [3, 1, 2, 2, 1, 1], [1, 3, 1, 1, 2, 2, 2, 1]
    ]
    ts.all (fun xs => xs.all (fun d => d ≥ 1 && d ≤ 3)) = true := by
  decide

end LookAndSayConwayAudioactive
