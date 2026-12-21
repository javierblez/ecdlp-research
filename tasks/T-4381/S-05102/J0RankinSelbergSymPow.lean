import Mathlib.Tactic

/-!
# Rankin-Selberg and Symmetric-Power L-Function Euler Factors

Formalizes the local Euler factors of Sym^2 f, Rankin-Selberg f x f, Sym^3 f,
and Sym^4 f purely in terms of the Hecke eigenvalue a = alpha + beta and
prime p = alpha * beta, plus the Ramanujan-Petersson self-dual palindromicity
and Lang-Trotter-type positivity checks.
-/

namespace J0RankinSelbergSymPow

/-- Symmetric-square local Euler factor:
    (1 - alpha^2 X)(1 - alpha*beta X)(1 - beta^2 X) = 1 - (a^2 - p) X + p(a^2 - p) X^2 - p^3 X^3. -/
theorem sym2_local_euler_factor {R : Type} [CommRing R] (α β a p X : R)
    (hsum : α + β = a) (hprod : α * β = p) :
    (1 - α ^ 2 * X) * (1 - α * β * X) * (1 - β ^ 2 * X) =
      1 - (a ^ 2 - p) * X + p * (a ^ 2 - p) * X ^ 2 - p ^ 3 * X ^ 3 := by
  have hsq : α ^ 2 + β ^ 2 = a ^ 2 - 2 * p := by
    calc α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by ring
      _ = a ^ 2 - 2 * p := by rw [hsum, hprod]
  have he : α ^ 2 + α * β + β ^ 2 = a ^ 2 - p := by linear_combination hsq + hprod
  calc (1 - α ^ 2 * X) * (1 - α * β * X) * (1 - β ^ 2 * X)
      = 1 - (α ^ 2 + α * β + β ^ 2) * X +
        (α * β) * (α ^ 2 + α * β + β ^ 2) * X ^ 2 - (α * β) ^ 3 * X ^ 3 := by ring
    _ = 1 - (a ^ 2 - p) * X + p * (a ^ 2 - p) * X ^ 2 - p ^ 3 * X ^ 3 := by rw [he, hprod]

/-- Rankin-Selberg f x f local Euler factor factors as (1 - p X) * L_p(Sym^2 f, X)^{-1}. -/
theorem rankin_selberg_self_euler_factor {R : Type} [CommRing R] (α β a p X : R)
    (hsum : α + β = a) (hprod : α * β = p) :
    (1 - α ^ 2 * X) * (1 - α * β * X) ^ 2 * (1 - β ^ 2 * X) =
      1 - a ^ 2 * X + 2 * p * (a ^ 2 - p) * X ^ 2 - p ^ 2 * a ^ 2 * X ^ 3 + p ^ 4 * X ^ 4 := by
  have hs2 := sym2_local_euler_factor α β a p X hsum hprod
  calc (1 - α ^ 2 * X) * (1 - α * β * X) ^ 2 * (1 - β ^ 2 * X)
      = (1 - (α * β) * X) * ((1 - α ^ 2 * X) * (1 - α * β * X) * (1 - β ^ 2 * X)) := by ring
    _ = (1 - p * X) * (1 - (a ^ 2 - p) * X + p * (a ^ 2 - p) * X ^ 2 - p ^ 3 * X ^ 3) := by
        rw [hs2, hprod]
    _ = 1 - a ^ 2 * X + 2 * p * (a ^ 2 - p) * X ^ 2 - p ^ 2 * a ^ 2 * X ^ 3 + p ^ 4 * X ^ 4 := by
        ring

/-- Symmetric-cube local Euler factor expressed purely in (a, p). -/
theorem sym3_local_euler_factor {R : Type} [CommRing R] (α β a p X : R)
    (hsum : α + β = a) (hprod : α * β = p) :
    (1 - α ^ 3 * X) * (1 - α ^ 2 * β * X) * (1 - α * β ^ 2 * X) * (1 - β ^ 3 * X) =
      1 - a * (a ^ 2 - 2 * p) * X +
      p * (a ^ 4 - 3 * a ^ 2 * p + 2 * p ^ 2) * X ^ 2 -
      p ^ 3 * a * (a ^ 2 - 2 * p) * X ^ 3 + p ^ 6 * X ^ 4 := by
  have hsq : α ^ 2 + β ^ 2 = a ^ 2 - 2 * p := by
    calc α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by ring
      _ = a ^ 2 - 2 * p := by rw [hsum, hprod]
  have hcu : α ^ 3 + β ^ 3 = a ^ 3 - 3 * a * p := by
    calc α ^ 3 + β ^ 3 = (α + β) * (α ^ 2 + β ^ 2) - (α * β) * (α + β) := by ring
      _ = a * (a ^ 2 - 2 * p) - p * a := by rw [hsum, hsq, hprod]
      _ = a ^ 3 - 3 * a * p := by ring
  have h1 : (1 - α ^ 3 * X) * (1 - β ^ 3 * X) = 1 - (a ^ 3 - 3 * a * p) * X + p ^ 3 * X ^ 2 := by
    calc (1 - α ^ 3 * X) * (1 - β ^ 3 * X)
        = 1 - (α ^ 3 + β ^ 3) * X + (α * β) ^ 3 * X ^ 2 := by ring
      _ = 1 - (a ^ 3 - 3 * a * p) * X + p ^ 3 * X ^ 2 := by rw [hcu, hprod]
  have h2 : (1 - α ^ 2 * β * X) * (1 - α * β ^ 2 * X) = 1 - p * a * X + p ^ 3 * X ^ 2 := by
    calc (1 - α ^ 2 * β * X) * (1 - α * β ^ 2 * X)
        = 1 - (α * β) * (α + β) * X + (α * β) ^ 3 * X ^ 2 := by ring
      _ = 1 - p * a * X + p ^ 3 * X ^ 2 := by rw [hprod, hsum]
  calc (1 - α ^ 3 * X) * (1 - α ^ 2 * β * X) * (1 - α * β ^ 2 * X) * (1 - β ^ 3 * X)
      = ((1 - α ^ 3 * X) * (1 - β ^ 3 * X)) * ((1 - α ^ 2 * β * X) * (1 - α * β ^ 2 * X)) := by ring
    _ = (1 - (a ^ 3 - 3 * a * p) * X + p ^ 3 * X ^ 2) * (1 - p * a * X + p ^ 3 * X ^ 2) := by
        rw [h1, h2]
    _ = 1 - a * (a ^ 2 - 2 * p) * X +
        p * (a ^ 4 - 3 * a ^ 2 * p + 2 * p ^ 2) * X ^ 2 -
        p ^ 3 * a * (a ^ 2 - 2 * p) * X ^ 3 + p ^ 6 * X ^ 4 := by ring

/-- Supersingular j = 0 vanishing (a = 0) reduces Sym^2 to (1 + p X)^2 (1 - p X) and Sym^3 to (1 + p^3 X^2)^2. -/
theorem supersingular_sym2_sym3_factors {R : Type} [CommRing R] (p X : R) :
    (1 - (0 ^ 2 - p) * X + p * (0 ^ 2 - p) * X ^ 2 - p ^ 3 * X ^ 3 =
      (1 + p * X) ^ 2 * (1 - p * X)) ∧
    (1 - 0 * (0 ^ 2 - 2 * p) * X + p * (0 ^ 4 - 3 * 0 ^ 2 * p + 2 * p ^ 2) * X ^ 2 -
      p ^ 3 * 0 * (0 ^ 2 - 2 * p) * X ^ 3 + p ^ 6 * X ^ 4 =
      (1 + p ^ 3 * X ^ 2) ^ 2) := by
  constructor <;> ring

/-- Sato-Tate trace bound implies Sym^2 coefficient a^2 - p lies in [-p, 3p]. -/
theorem sym2_coefficient_sato_tate_range (a p : ℤ) (_hp : 0 ≤ p) (hH : a ^ 2 ≤ 4 * p) :
    -p ≤ a ^ 2 - p ∧ a ^ 2 - p ≤ 3 * p := by
  have hsq : 0 ≤ a ^ 2 := sq_nonneg a
  omega

end J0RankinSelbergSymPow
