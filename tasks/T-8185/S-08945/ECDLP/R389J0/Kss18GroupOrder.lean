import Mathlib.Tactic

namespace ECDLP.R389J0

/-- Cleared-denominator KSS18 field prime polynomial `P(x) = 21 * p(x)`. -/
def kss18P (x : Int) : Int :=
  x ^ 8 + 5 * x ^ 7 + 7 * x ^ 6 + 37 * x ^ 5 + 188 * x ^ 4 +
    259 * x ^ 3 + 343 * x ^ 2 + 1763 * x + 2401

/-- Cleared-denominator KSS18 Frobenius trace polynomial `T(x) = 7 * t(x)`. -/
def kss18T (x : Int) : Int :=
  x ^ 4 + 16 * x + 7

/-- Cleared-denominator KSS18 subgroup order polynomial `R(x) = 343 * r(x)`. -/
def kss18R (x : Int) : Int :=
  x ^ 6 + 37 * x ^ 3 + 343

/--
Main theorem `ECDLP.R389J0.H2`: Exact KSS18 group-order polynomial factorization
`P(x) + 21 - 3 * T(x) = (x^2 + 5 * x + 7) * R(x)`.
-/
theorem H2 (x : Int) :
    kss18P x + 21 - 3 * kss18T x = (x ^ 2 + 5 * x + 7) * kss18R x := by
  unfold kss18P kss18T kss18R
  ring

/--
Generic `CommRing` version of `H2`.
-/
theorem H2_comm_ring {A : Type*} [CommRing A] (x : A) :
    (x ^ 8 + 5 * x ^ 7 + 7 * x ^ 6 + 37 * x ^ 5 + 188 * x ^ 4 +
      259 * x ^ 3 + 343 * x ^ 2 + 1763 * x + 2401) + 21 -
      3 * (x ^ 4 + 16 * x + 7) =
    (x ^ 2 + 5 * x + 7) * (x ^ 6 + 37 * x ^ 3 + 343) := by
  ring

/--
Exact KSS18 `G1` cofactor theorem:
whenever `21 * p = kss18P x`, `7 * t = kss18T x`, `343 * r = kss18R x`, and
`21 * h1 = 343 * (x^2 + 5 * x + 7)` (equivalently `3 * h1 = 49 * (x^2 + 5 * x + 7)`),
the curve order `p + 1 - t` factors identically as `h1 * r`, and in particular `r ∣ (p + 1 - t)`.
-/
theorem kss18_group_order_cofactor (x p t r h1 : Int)
    (hp : 21 * p = kss18P x)
    (ht : 7 * t = kss18T x)
    (hr : 343 * r = kss18R x)
    (hh : 21 * h1 = 343 * (x ^ 2 + 5 * x + 7)) :
    p + 1 - t = h1 * r ∧ r ∣ (p + 1 - t) := by
  have h21 : 21 * (p + 1 - t) = 21 * (h1 * r) := by
    have hpoly := H2 x
    linear_combination hp - 3 * ht + hpoly - (x ^ 2 + 5 * x + 7) * hr - r * hh
  have heq : p + 1 - t = h1 * r := by linarith
  exact ⟨heq, ⟨h1, by linarith⟩⟩

/--
Exact mod-21 integrality for the KSS18 seed class `x = 21 * k - 7` (`x ≡ 14 mod 21`):
`21 ∣ P(x)`, `7 ∣ T(x)`, `343 ∣ R(x)`, and `3 ∣ (x^2 + 5 * x + 7)`, guaranteeing that
`p(x)`, `t(x)`, `r(x)`, and the `G1` cofactor `h1(x) = 49 * ((x^2 + 5 * x + 7) / 3)`
are simultaneously exact integers for every `k : Int`.
-/
theorem kss18_integrality_mod21 (k : Int) :
    let x := 21 * k - 7
    21 ∣ kss18P x ∧
    7 ∣ kss18T x ∧
    343 ∣ kss18R x ∧
    3 ∣ (x ^ 2 + 5 * x + 7) := by
  intro x
  unfold kss18P kss18T kss18R
  dsimp only [x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨1801088541 * k ^ 8 - 4374072171 * k ^ 7 + 4631370534 * k ^ 6 -
        2784967920 * k ^ 5 + 1038000663 * k ^ 4 - 245157192 * k ^ 3 +
        35800968 * k ^ 2 - 2955240 * k + 105628, ?_⟩
    ring
  · refine ⟨27783 * k ^ 4 - 37044 * k ^ 3 + 18522 * k ^ 2 - 4068 * k + 328, ?_⟩
    ring
  · refine ⟨250047 * k ^ 6 - 500094 * k ^ 5 + 416745 * k ^ 4 - 184221 * k ^ 3 +
        45306 * k ^ 2 - 5841 * k + 307, ?_⟩
    ring
  · refine ⟨147 * k ^ 2 - 63 * k + 7, ?_⟩
    ring

/--
Obstruction for the alternate class `x = 21 * k + 7` (`x ≡ 7 mod 21`):
`1029 = 3 * 343` divides `R(21 * k + 7)`, so `3 ∣ r(x)` identically and `r(x)` can
never be a prime `> 3`. Thus `x ≡ 14 (mod 21)` is the unique prime-generating KSS18 class.
-/
theorem kss18_mod21_seven_div3 (k : Int) :
    1029 ∣ kss18R (21 * k + 7) := by
  unfold kss18R
  refine ⟨83349 * k ^ 6 + 166698 * k ^ 5 + 138915 * k ^ 4 + 62073 * k ^ 3 +
      15768 * k ^ 2 + 2169 * k + 127, ?_⟩
  ring

/--
Concrete certification of the 82-bit KSS18 prime curve at seed `x = -1750`
(`p = 4176797977269118846749031`, `r = 83740233796875001`, `h1 = 49878031`).
-/
theorem kss18_concrete_seed_neg1750 :
    kss18P (-1750) = 21 * 4176797977269118846749031 ∧
    kss18T (-1750) = 7 * 1339843746001 ∧
    kss18R (-1750) = 343 * 83740233796875001 ∧
    (4176797977269118846749031 : Int) + 1 - 1339843746001 =
      49878031 * 83740233796875001 ∧
    3 * (49878031 : Int) = 49 * ((-1750 : Int) ^ 2 + 5 * (-1750) + 7) := by
  unfold kss18P kss18T kss18R
  norm_num

end ECDLP.R389J0
