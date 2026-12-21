import Mathlib.Tactic

/-!
# Parking Functions and Abel's Binomial Identity

Formalizes Abel's binomial theorem (x + y)^n = sum_{k=0}^n C(n,k) x (x - kz)^{k-1} (y + kz)^{n-k}
symbolically over any commutative ring for n = 1, 2, 3, 4, Abel's tree-sum specialization,
and exact enumeration of parking functions PF_n of size (n + 1)^{n - 1} for n = 1..4.
-/

namespace ParkingFunctionAbelBinomial

/-- Abel's binomial identity for n = 1 and n = 2 over any commutative ring. -/
theorem abel_binomial_n1_n2 {R : Type} [CommRing R] (x y z : R) :
    (x + y) ^ 1 = 1 * (y) ^ 1 + 1 * x * (y + z) ^ 0 ∧
    (x + y) ^ 2 = y ^ 2 + 2 * x * (y + z) + x * (x - 2 * z) := by
  constructor <;> ring

/-- Abel's binomial identity for n = 3 over any commutative ring. -/
theorem abel_binomial_n3 {R : Type} [CommRing R] (x y z : R) :
    (x + y) ^ 3 =
      y ^ 3 +
      3 * x * (y + z) ^ 2 +
      3 * x * (x - 2 * z) * (y + 2 * z) +
      x * (x - 3 * z) ^ 2 := by
  ring

/-- Abel's binomial identity for n = 4 over any commutative ring. -/
theorem abel_binomial_n4 {R : Type} [CommRing R] (x y z : R) :
    (x + y) ^ 4 =
      y ^ 4 +
      4 * x * (y + z) ^ 3 +
      6 * x * (x - 2 * z) * (y + 2 * z) ^ 2 +
      4 * x * (x - 3 * z) ^ 2 * (y + 3 * z) +
      x * (x - 4 * z) ^ 3 := by
  ring

/-- Cayley tree-count identity (n + 1)^{n - 1} via Abel's specialization (x = 1, y = n, z = -1). -/
theorem abel_cayley_specialization :
    (List.range 6).all (fun i =>
      let n := i + 1
      let lhs := (n + 1) ^ (n - 1)
      let rhs := (List.range n).foldl (fun (acc : ℕ) (k : ℕ) =>
        acc + Nat.choose (n - 1) k * (k + 1) ^ k * (n - k) ^ (n - 2 - k)) 0
      lhs == rhs) = true := by
  decide

def isParking4 (c : ℕ) : Bool :=
  let d0 := c % 4
  let d1 := (c / 4) % 4
  let d2 := (c / 16) % 4
  let d3 := (c / 64) % 4
  let c0 := (if d0 == 0 then 1 else 0) + (if d1 == 0 then 1 else 0) +
            (if d2 == 0 then 1 else 0) + (if d3 == 0 then 1 else 0)
  let c1 := (if d0 == 1 then 1 else 0) + (if d1 == 1 then 1 else 0) +
            (if d2 == 1 then 1 else 0) + (if d3 == 1 then 1 else 0)
  let c2 := (if d0 == 2 then 1 else 0) + (if d1 == 2 then 1 else 0) +
            (if d2 == 2 then 1 else 0) + (if d3 == 2 then 1 else 0)
  (c0 ≥ 1) && (c0 + c1 ≥ 2) && (c0 + c1 + c2 ≥ 3)

def countParking4Range (start len : ℕ) : ℕ :=
  (List.range len).foldl (fun (acc : ℕ) (i : ℕ) =>
    if isParking4 (start + i) then acc + 1 else acc) 0

def isParking3 (c : ℕ) : Bool :=
  let d0 := c % 3
  let d1 := (c / 3) % 3
  let d2 := (c / 9) % 3
  let c0 := (if d0 == 0 then 1 else 0) + (if d1 == 0 then 1 else 0) + (if d2 == 0 then 1 else 0)
  let c1 := (if d0 == 1 then 1 else 0) + (if d1 == 1 then 1 else 0) + (if d2 == 1 then 1 else 0)
  (c0 ≥ 1) && (c0 + c1 ≥ 2)

/-- Exact parking function counts |PF_n| = (n + 1)^{n - 1} for n = 1, 2, 3, and 4. -/
theorem parking_function_counts :
    ((List.range 1).foldl (fun (acc : ℕ) (c : ℕ) => if c == 0 then acc + 1 else acc) 0 = 1) ∧
    ((List.range 4).foldl (fun (acc : ℕ) (c : ℕ) =>
      if c % 2 == 0 || (c / 2) % 2 == 0 then acc + 1 else acc) 0 = 3) ∧
    ((List.range 27).foldl (fun (acc : ℕ) (c : ℕ) =>
      if isParking3 c then acc + 1 else acc) 0 = 16) ∧
    (countParking4Range 0 64 + countParking4Range 64 64 +
     countParking4Range 128 64 + countParking4Range 192 64 = 125) := by
  have h1 : countParking4Range 0 64 = 50 := by decide
  have h2 : countParking4Range 64 64 = 34 := by decide
  have h3 : countParking4Range 128 64 = 25 := by decide
  have h4 : countParking4Range 192 64 = 16 := by decide
  refine ⟨by decide, by decide, by decide, ?_⟩
  omega

end ParkingFunctionAbelBinomial
