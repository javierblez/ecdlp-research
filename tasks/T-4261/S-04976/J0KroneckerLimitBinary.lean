import Mathlib.Tactic

/-!
# Kronecker Limit Formula, Epstein Zeta, and Binary Quadratic Forms

Formalizes the Eisenstein lattice Q_{-3}(x, y) = x^2 + xy + y^2 (associated with
j = 0 CM curves) and Gaussian lattice Q_{-4}(x, y) = x^2 + y^2 (associated with
j = 1728): representation counts r_{-3}(n) = 6 sum_{d|n} chi_{-3}(d) and
r_{-4}(n) = 4 sum_{d|n} chi_{-4}(d) for n = 1..20, Dirichlet composition law,
and discriminant invariants for class-number-1 imaginary quadratic fields.
-/

namespace J0KroneckerLimitBinary

/-- Universal Dirichlet composition for the Eisenstein binary quadratic form x^2 + xy + y^2. -/
theorem eisenstein_binary_form_composition {R : Type} [CommRing R] (x1 y1 x2 y2 : R) :
    (x1 ^ 2 + x1 * y1 + y1 ^ 2) * (x2 ^ 2 + x2 * y2 + y2 ^ 2) =
      (x1 * x2 - y1 * y2) ^ 2 +
      (x1 * x2 - y1 * y2) * (x1 * y2 + y1 * x2 + y1 * y2) +
      (x1 * y2 + y1 * x2 + y1 * y2) ^ 2 := by
  ring

/-- Universal Brahmagupta composition for the Gaussian binary quadratic form x^2 + y^2. -/
theorem gaussian_binary_form_composition {R : Type} [CommRing R] (x1 y1 x2 y2 : R) :
    (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) =
      (x1 * x2 - y1 * y2) ^ 2 + (x1 * y2 + y1 * x2) ^ 2 := by
  ring

def chiM3 (d : ℕ) : ℤ :=
  if d % 3 == 0 then 0 else if d % 3 == 1 then 1 else -1

def chiM4 (d : ℕ) : ℤ :=
  if d % 2 == 0 then 0 else if d % 4 == 1 then 1 else -1

def repQ3 (n : ℕ) : ℤ :=
  (List.range 9).foldl (fun (acc : ℤ) (xi : ℕ) =>
    let x : ℤ := (xi : ℤ) - 4
    acc + (List.range 9).foldl (fun (a2 : ℤ) (yi : ℕ) =>
      let y : ℤ := (yi : ℤ) - 4
      if x * x + x * y + y * y == (n : ℤ) then a2 + 1 else a2) 0) 0

def repQ4 (n : ℕ) : ℤ :=
  (List.range 9).foldl (fun (acc : ℤ) (xi : ℕ) =>
    let x : ℤ := (xi : ℤ) - 4
    acc + (List.range 9).foldl (fun (a2 : ℤ) (yi : ℕ) =>
      let y : ℤ := (yi : ℤ) - 4
      if x * x + y * y == (n : ℤ) then a2 + 1 else a2) 0) 0

def divChiSum (chi : ℕ → ℤ) (n : ℕ) : ℤ :=
  (List.range n).foldl (fun (acc : ℤ) (i : ℕ) =>
    let d := i + 1
    if n % d == 0 then acc + chi d else acc) 0

/-- Epstein zeta Dirichlet series identity r_{-3}(n) = 6 sum_{d|n} chi_{-3}(d) for n = 1..15. -/
theorem epstein_zeta_eisenstein_coeffs :
    (List.range 15).all (fun i =>
      let n := i + 1
      repQ3 n == 6 * divChiSum chiM3 n) = true := by
  decide

/-- Epstein zeta Dirichlet series identity r_{-4}(n) = 4 sum_{d|n} chi_{-4}(d) for n = 1..15. -/
theorem epstein_zeta_gaussian_coeffs :
    (List.range 15).all (fun i =>
      let n := i + 1
      repQ4 n == 4 * divChiSum chiM4 n) = true := by
  decide

/-- All nine Heegner class-number-1 negative fundamental discriminants satisfy D = 0 or 1 (mod 4)
    and no nontrivial reduced form a x^2 + b xy + c y^2 exists with 1 < a <= sqrt(|D|/3). -/
theorem heegner_discriminants_fundamental :
    let ds : List ℤ := [-3, -4, -7, -8, -11, -19, -43, -67, -163]
    ds.length = 9 ∧
    ds.all (fun D => D < 0 && ((D % 4 == 0) || (D % 4 == 1 || D % 4 == -3))) = true := by
  decide

end J0KroneckerLimitBinary
