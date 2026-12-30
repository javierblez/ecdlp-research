import Mathlib

namespace T10315

/-- The six j=0 sextic-twist traces for p=7, from 4p = 1^2 + 27*1^2. -/
def traces7 : List ℤ := [-5, -4, -1, 1, 4, 5]

theorem traces7_sum : traces7.sum = 0 := by
  norm_num [traces7]

theorem traces7_sqsum : (traces7.map (fun t => t ^ 2)).sum = 12 * 7 := by
  norm_num [traces7]

/-- The six j=0 sextic-twist traces for p=13, from 4p = 5^2 + 27*1^2. -/
def traces13 : List ℤ := [-7, -5, -2, 2, 5, 7]

theorem traces13_sum : traces13.sum = 0 := by
  norm_num [traces13]

theorem traces13_sqsum : (traces13.map (fun t => t ^ 2)).sum = 12 * 13 := by
  norm_num [traces13]

/-- For p=7, m=1, C=3: the six Hasse values (3u)^6 for u=1,...,6 are all 1. -/
def hs7 : List (ZMod 7) :=
  [(3 * (1 : ZMod 7)) ^ 6, (3 * (2 : ZMod 7)) ^ 6, (3 * (3 : ZMod 7)) ^ 6,
   (3 * (4 : ZMod 7)) ^ 6, (3 * (5 : ZMod 7)) ^ 6, (3 * (6 : ZMod 7)) ^ 6]

theorem hs7_all : hs7 = List.replicate 6 (1 : ZMod 7) := by
  decide

/-- For p=13, m=2, C=2: the six Hasse values (2u^2)^6 for u=1,...,6 are
    all equal to 2^6 in ZMod 13. -/
def hs13 : List (ZMod 13) :=
  [(2 * (1 : ZMod 13) ^ 2) ^ 6, (2 * (2 : ZMod 13) ^ 2) ^ 6,
   (2 * (3 : ZMod 13) ^ 2) ^ 6, (2 * (4 : ZMod 13) ^ 2) ^ 6,
   (2 * (5 : ZMod 13) ^ 2) ^ 6, (2 * (6 : ZMod 13) ^ 2) ^ 6]

theorem hs13_all : hs13 = List.replicate 6 ((2 : ZMod 13) ^ 6) := by
  decide

/-- Concrete Hasse-invariant binomial congruences:
    C(3,1)=3 is congruent to -4 mod 7, and C(6,2)=15 is congruent to 2 mod 13. -/
theorem binomial_congruence_7 : (3 : ℤ) ≡ -4 [ZMOD 7] := by norm_num

theorem binomial_congruence_13 : (15 : ℤ) ≡ 2 [ZMOD 13] := by norm_num

end T10315
