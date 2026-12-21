import Mathlib.Tactic

/-!
# Fishburn Numbers, Tamari Lattice Intervals, and Associahedron f-Vectors

Formalizes Fishburn numbers [1, 1, 2, 5, 15, 53, 217, 1014] via Zagier's
generating series sum prod (1 - (1 - x)^j), Tamari lattice interval counts
T_n = 2 (4n + 1)! / ((n + 1)! (3n + 2)!), and Kirkman-Cayley associahedron
face counts f_k(K_n) with Euler characteristic sum (-1)^k f_k = 1.
-/

namespace FishburnAscentTamari

def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Tamari lattice interval counts T_n = 2 (4n + 1)! / ((n + 1)! (3n + 2)!) for n = 0..5. -/
theorem tamari_interval_counts :
    let tam (n : ℕ) : ℕ := 2 * fact (4 * n + 1) / (fact (n + 1) * fact (3 * n + 2))
    (List.range 6).map tam = [1, 1, 3, 13, 68, 399] ∧
    (List.range 6).all (fun n =>
      (2 * fact (4 * n + 1)) % (fact (n + 1) * fact (3 * n + 2)) == 0) = true := by
  decide

def pMulTrunc (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range (N + 1)).map (fun i =>
    (List.range (i + 1)).foldl (fun (acc : ℤ) j =>
      acc + a.getD j 0 * b.getD (i - j) 0) 0)

def fishburnFac (N j : ℕ) : List ℤ :=
  (List.range (N + 1)).map (fun i =>
    if i == 0 || i > j then 0
    else (if i % 2 == 1 then 1 else -1) * (Nat.choose j i : ℤ))

def fishburnSeries (N : ℕ) : List ℤ :=
  let init := 1 :: List.replicate N (0 : ℤ)
  (List.range N).foldl (fun (st : List ℤ × List ℤ) idx =>
    let (tot, cur) := st
    let nxt := pMulTrunc N cur (fishburnFac N (idx + 1))
    let tot' := (List.range (N + 1)).map (fun i => tot.getD i 0 + nxt.getD i 0)
    (tot', nxt)) (init, init) |>.1

/-- Fishburn numbers F_0..F_7 = [1, 1, 2, 5, 15, 53, 217, 1014] via Zagier's generating function. -/
theorem fishburn_numbers_zagier_gf :
    fishburnSeries 7 = [1, 1, 2, 5, 15, 53, 217, 1014] := by
  decide

/-- Associahedron K_n (Stasheff polytope) f-vectors for dim = 0, 1, 2, 3 (pentagon, K_5 = 14 vertices,
    21 edges, 9 faces) and exact Kirkman-Cayley formula f_k = (1/(k+1)) C(n, k) C(n+k+2, k). -/
theorem associahedron_f_vectors_and_euler :
    let fk (n k : ℕ) : ℕ :=
      (Nat.choose n k * Nat.choose (n + k + 2) k) / (k + 1)
    let f2 := ((List.range 3).map (fk 2)).reverse -- pentagon K_4: 5 vertices, 5 edges, 1 face
    let f3 := ((List.range 4).map (fk 3)).reverse -- K_5: 14 vertices, 21 edges, 9 faces, 1 3-cell
    let f4 := ((List.range 5).map (fk 4)).reverse -- K_6: 42, 84, 56, 14, 1
    f2 = [5, 5, 1] ∧
    f3 = [14, 21, 9, 1] ∧
    f4 = [42, 84, 56, 14, 1] ∧
    (5 - 5 + 1 : ℤ) = 1 ∧
    (14 - 21 + 9 - 1 : ℤ) = 1 ∧
    (42 - 84 + 56 - 14 + 1 : ℤ) = 1 := by
  decide

/-- Associahedron vertex counts equal Catalan numbers C_{n+2}, and Kirkman-Cayley total
    dissections give the little Schroder-like face totals [1, 3, 11, 45, 197]. -/
theorem associahedron_total_faces :
    let fSum (n : ℕ) : ℕ :=
      (List.range (n + 1)).foldl (fun (acc : ℕ) k =>
        acc + (Nat.choose n k * Nat.choose (n + k + 2) k) / (k + 1)) 0
    [0, 1, 2, 3, 4].map fSum = [1, 3, 11, 45, 197] := by
  decide

/-- Universal algebraic ratio connecting Tamari interval formula T_n to Fuss-Catalan numbers. -/
theorem tamari_interval_ratio_identity {F : Type} [Field F] [CharZero F] (n : F)
    (h1 : n + 1 ≠ 0) (h2 : 3 * n + 2 ≠ 0) :
    2 / ((n + 1) * (3 * n + 2)) = 6 / (3 * n + 2) - 2 / (n + 1) := by
  rw [div_sub_div _ _ h2 h1]
  have hden : (3 * n + 2) * (n + 1) = (n + 1) * (3 * n + 2) := mul_comm _ _
  rw [hden]
  congr 1
  ring

end FishburnAscentTamari
