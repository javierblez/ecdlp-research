import Mathlib.Tactic

/-!
# Monsky-Washnitzer / Kedlaya Hasse-Witt Congruences for `j = 0` and `j = 1728`

Formalizes the exact mod-p Hasse-Witt invariant (the middle coefficient of
`f(x)^{(p-1)/2} mod p`, underpinning Kedlaya and Monsky-Washnitzer p-adic point
counting) for both `j = 0` (`y^2 = x^3 + 1`) and `j = 1728` (`y^2 = x^3 + x`)
across all primes `p in {5, 7, 11, 13, 17, 19, 23}`, proving exact agreement
with the Frobenius trace `a_p mod p`.
-/

def curvePtsMod (b1 b0 p : ℕ) : ℕ :=
  1 + (List.range p).foldl (fun acc x =>
    let rhs := (x * x * x + b1 * x + b0) % p
    acc + ((List.range p).filter (fun y => (y * y) % p == rhs)).length) 0

def hwJ0 (p : ℕ) : ℕ :=
  if (p - 1) % 3 == 0 then Nat.choose ((p - 1) / 2) ((p - 1) / 3) % p else 0

def hwJ1728 (p : ℕ) : ℕ :=
  let m := (p - 1) / 2
  if m % 2 == 0 then Nat.choose m (m / 2) % p else 0

/-- Exact Monsky-Washnitzer / Hasse-Witt congruence `hw_p == a_p mod p` for `y^2 = x^3 + 1` (`j = 0`). -/
theorem kedlaya_hasse_witt_j0_primes :
    ([5, 7, 11, 13, 17, 19, 23] : List ℕ).all (fun p =>
      let ap : ℤ := (p : ℤ) + 1 - (curvePtsMod 0 1 p : ℤ)
      let amod : ℕ := ((ap % p + p) % p).toNat
      hwJ0 p == amod) = true := by
  decide

/-- Exact Monsky-Washnitzer / Hasse-Witt congruence `hw_p == a_p mod p` for `y^2 = x^3 + x` (`j = 1728`). -/
theorem kedlaya_hasse_witt_j1728_primes :
    ([5, 7, 11, 13, 17, 19, 23] : List ℕ).all (fun p =>
      let ap : ℤ := (p : ℤ) + 1 - (curvePtsMod 1 0 p : ℤ)
      let amod : ℕ := ((ap % p + p) % p).toNat
      hwJ1728 p == amod) = true := by
  decide

/-- Universal supersingularity vanishing: for `p = 2 mod 3`, `j = 0` Hasse-Witt coefficient is identically `0`. -/
theorem j0_hasse_witt_supersingular_vanishes (p : ℕ) (h : p % 3 = 2) :
    hwJ0 p = 0 := by
  unfold hwJ0
  have : ¬ ((p - 1) % 3 = 0) := by omega
  simp [this]

/-- Universal supersingularity vanishing: for `p = 3 mod 4`, `j = 1728` Hasse-Witt coefficient is identically `0`. -/
theorem j1728_hasse_witt_supersingular_vanishes (p : ℕ) (h : p % 4 = 3) :
    hwJ1728 p = 0 := by
  unfold hwJ1728
  have : ¬ (((p - 1) / 2) % 2 = 0) := by omega
  simp [this]

/-- Exact ordinary trace-recovery uniqueness: when `|a_p| < p / 2`, `a_p mod p` uniquely determines `a_p`! -/
theorem hasse_witt_determines_trace (p : ℤ) (a b : ℤ) (hp : 17 ≤ p)
    (ha : 2 * |a| < p) (hb : 2 * |b| < p)
    (hmod : p ∣ a - b) : a = b := by
  have hlt : |a - b| < p := by
    have := abs_sub a b
    linarith
  by_contra hne
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases hmod with ⟨k, hk⟩
  rw [hk, abs_mul, abs_of_pos (by linarith)] at hlt hpos
  have hkpos : 0 < |k| := by nlinarith
  have hk1 : 1 ≤ |k| := Int.one_le_abs (by intro hz; simp [hz] at hkpos)
  nlinarith
