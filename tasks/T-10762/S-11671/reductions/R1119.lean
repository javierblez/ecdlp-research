import Mathlib

namespace ECDLP.R1119

/-- Elementary integer AM-GM ingredient over `Nat`: `2ab <= a^2 + b^2`.
Proved by splitting on `a <= b` and completing the square with an explicit
nonnegative `d^2` remainder, avoiding subtraction on `Nat`. -/
private lemma two_mul_le_sq_add_sq (a b : Nat) :
    2 * a * b <= a ^ 2 + b ^ 2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      2 * a * (a + d) = 2 * a ^ 2 + 2 * a * d := by ring
      _ <= 2 * a ^ 2 + 2 * a * d + d ^ 2 := Nat.le_add_right _ _
      _ = a ^ 2 + (a + d) ^ 2 := by ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      2 * (b + d) * b = 2 * b ^ 2 + 2 * b * d := by ring
      _ <= 2 * b ^ 2 + 2 * b * d + d ^ 2 := Nat.le_add_right _ _
      _ = (b + d) ^ 2 + b ^ 2 := by ring

/-- Exact integer AM-GM square inequality over `Nat`: `4ab <= (a+b)^2`. -/
private lemma four_mul_le_sq_add (a b : Nat) :
    4 * a * b <= (a + b) ^ 2 := by
  have h2 : 2 * a * b <= a ^ 2 + b ^ 2 := two_mul_le_sq_add_sq a b
  have hsq : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
  rw [hsq]
  calc
    4 * a * b = 2 * a * b + 2 * a * b := by ring
    _ <= 2 * a * b + (a ^ 2 + b ^ 2) :=
      Nat.add_le_add_left h2 (2 * a * b)
    _ = a ^ 2 + 2 * a * b + b ^ 2 := by ring

/-- R1119 Step 2: Hellman / Oechslin rainbow-table chain-coverage and
preprocessing conservation.

Variables:
- `ell` is the number of independent reduction tables (`ell >= 1`);
- `m` is the number of chains per table;
- `t` is the chain length;
- `r` is the prime subgroup order;
- `S` is stored endpoints;
- `Wpre` is table-generation preprocessing work;
- `Ton` is online lookup work for a single instance;
- `Wtot` is total single-instance work.

Hypotheses:
- `1 <= ell`                     (`ell >= 1`, at least one table);
- `r <= ell * m * t`             (full-group coverage `ell*m*t >= r`);
- `ell * m <= S`                 (stored endpoints `S >= ell*m`);
- `ell * m * t <= Wpre`          (preprocessing work `Wpre >= ell*m*t`);
- `ell * t <= Ton`               (online lookup work `Ton >= ell*t`);
- `Wpre + Ton <= Wtot`           (total-work accounting `Wtot >= Wpre + Ton`).

Conclusions:
- (a) `r <= Wpre` and `r <= Wtot`;
- (b) `r <= ell * r` and `ell * r <= S * Ton` (hence `r <= S * Ton`);
- (c) `4 * r <= (S + Ton)^2`.
-/
theorem H2 (ell m t r S Wpre Ton Wtot : Nat)
    (hell : 1 <= ell)
    (hcov : r <= ell * m * t)
    (hS : ell * m <= S)
    (hpre : ell * m * t <= Wpre)
    (hTon : ell * t <= Ton)
    (htot : Wpre + Ton <= Wtot) :
    (r <= Wpre) ∧
    (r <= Wtot) ∧
    (r <= ell * r) ∧
    (ell * r <= S * Ton) ∧
    (r <= S * Ton) ∧
    (4 * r <= (S + Ton) ^ 2) := by
  -- (a) Preprocessing work and total work both dominate full coverage r.
  have hWpre : r <= Wpre := le_trans hcov hpre
  have hWpreTon : Wpre <= Wpre + Ton := Nat.le_add_right Wpre Ton
  have hWtot : r <= Wtot := le_trans hWpre (le_trans hWpreTon htot)
  -- (b) Coverage gives r <= ell*r, and products of lower bounds give
  -- (ell*m)*(ell*t) = ell*(ell*m*t) <= S*Ton.
  have hellr : r <= ell * r := by
    calc
      r = 1 * r := by ring
      _ <= ell * r := Nat.mul_le_mul_right r hell
  have hcov_scaled : ell * r <= ell * (ell * m * t) :=
    Nat.mul_le_mul_left ell hcov
  have hprod : (ell * m) * (ell * t) <= S * Ton :=
    Nat.mul_le_mul hS hTon
  have hSTon : ell * r <= S * Ton := by
    calc
      ell * r <= ell * (ell * m * t) := hcov_scaled
      _ = (ell * m) * (ell * t) := by ring
      _ <= S * Ton := hprod
  have hrSTon : r <= S * Ton := le_trans hellr hSTon
  -- (c) Integer AM-GM applied to storage S and online lookup work Ton.
  have hrprod : 4 * r <= 4 * (S * Ton) := Nat.mul_le_mul_left 4 hrSTon
  have hamgm : 4 * S * Ton <= (S + Ton) ^ 2 := four_mul_le_sq_add S Ton
  have hsquare : 4 * r <= (S + Ton) ^ 2 := by
    calc
      4 * r <= 4 * (S * Ton) := hrprod
      _ = 4 * S * Ton := by ring
      _ <= (S + Ton) ^ 2 := hamgm
  exact ⟨hWpre, hWtot, hellr, hSTon, hrSTon, hsquare⟩

end ECDLP.R1119
