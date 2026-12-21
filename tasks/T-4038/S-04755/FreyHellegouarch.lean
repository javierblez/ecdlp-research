import Mathlib.Tactic

/-!
# Frey-Hellegouarch Elliptic Curve `y^2 = x(x - A)(x + B)` Invariants & Semistability (D-05)

Original Lean 4 + Mathlib formalization of the exact Weierstrass invariants
and discriminant factorization of the Frey-Hellegouarch curve
`E_{A,B} : y^2 = x * (x - A) * (x + B)` (`A + B = C`, `T-0001`):

1. `frey_c4_exact`: **`c_4 = 16 * (A^2 + A*B + B^2)`** (always positive for
   nonzero real `A, B`!).
2. `frey_c6_exact`: **`c_6 = 32 * (A - B) * (2*A + B) * (A + 2*B)`**.
3. `frey_disc_exact`: **`Δ = 16 * (A * B * (A + B))^2`** (the legendary
   Fermat-solution square-power discriminant `16 * (abc)^{2p}`!).
4. `frey_syzygy`: `1728 * Δ = c_4^3 - c_6^2` identically over ANY `CommRing R`.
5. `frey_j_inv_exact`: for `A * B * (A + B) ≠ 0`,
   **`j(E_{A,B}) = 256 * (A^2 + A*B + B^2)^3 / (A * B * (A + B))^2`**!
6. `frey_odd_prime_semistable`: for any odd prime `p` with `gcd(A, B) = 1`,
   `p` CANNOT divide both `c_4` and `Δ` (proving multiplicative / semistable
   reduction at every odd prime dividing `A*B*C`!).
-/

namespace FreyHellegouarch

def b2 {R : Type*} [CommRing R] (A B : R) : R := 4 * (B - A)
def b4 {R : Type*} [CommRing R] (A B : R) : R := -2 * A * B
def b8 {R : Type*} [CommRing R] (A B : R) : R := -(A * B) ^ 2

def c4 {R : Type*} [CommRing R] (A B : R) : R :=
  b2 A B ^ 2 - 24 * b4 A B

def c6 {R : Type*} [CommRing R] (A B : R) : R :=
  -(b2 A B) ^ 3 + 36 * b2 A B * b4 A B

def disc {R : Type*} [CommRing R] (A B : R) : R :=
  -(b2 A B) ^ 2 * b8 A B - 8 * b4 A B ^ 3

/-- **1. Exact `c_4` invariant**: `c_4 = 16 * (A^2 + A*B + B^2)`. -/
theorem frey_c4_exact {R : Type*} [CommRing R] (A B : R) :
    c4 A B = 16 * (A ^ 2 + A * B + B ^ 2) := by
  unfold c4 b2 b4; ring

/-- **2. Exact `c_6` invariant**: `c_6 = 32 * (A - B) * (2*A + B) * (A + 2*B)`. -/
theorem frey_c6_exact {R : Type*} [CommRing R] (A B : R) :
    c6 A B = 32 * (A - B) * (2 * A + B) * (A + 2 * B) := by
  unfold c6 b2 b4; ring

/-- **3. Exact discriminant**: `Δ = 16 * (A * B * (A + B))^2`. -/
theorem frey_disc_exact {R : Type*} [CommRing R] (A B : R) :
    disc A B = 16 * (A * B * (A + B)) ^ 2 := by
  unfold disc b2 b4 b8; ring

/-- **4. Exact fundamental syzygy**: `1728 * Δ = c_4^3 - c_6^2`. -/
theorem frey_syzygy {R : Type*} [CommRing R] (A B : R) :
    1728 * disc A B = c4 A B ^ 3 - c6 A B ^ 2 := by
  rw [frey_disc_exact, frey_c4_exact, frey_c6_exact]; ring

/-- **5. Exact `j`-invariant**: `c_4^3 / Δ = 256 * (A^2 + AB + B^2)^3 / (A*B*(A+B))^2`. -/
theorem frey_j_inv_exact {F : Type*} [Field F] {A B : F}
    (h16 : (16 : F) ≠ 0) (hABC : (A * B * (A + B)) ^ 2 ≠ 0) :
    c4 A B ^ 3 / disc A B = 256 * (A ^ 2 + A * B + B ^ 2) ^ 3 / (A * B * (A + B)) ^ 2 := by
  rw [frey_c4_exact, frey_disc_exact]
  rw [div_eq_div_iff (mul_ne_zero h16 hABC) hABC]
  ring

/-- **6. Semistability at every odd prime `p`**: if `gcd(A, B) = 1` and `p` is an
odd prime, `p` CANNOT divide both `c_4(A, B)` and `disc(A, B)`! -/
theorem frey_odd_prime_semistable {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2)
    {A B : ℤ} (hcop : Int.gcd A B = 1)
    (hc4 : (p : ℤ) ∣ c4 A B) (hΔ : (p : ℤ) ∣ disc A B) : False := by
  have hp_not16 : ¬ (p : ℤ) ∣ 16 := by
    intro h16
    have hn : p ∣ 16 := Int.ofNat_dvd.mp h16
    have : p ∣ 2 := hp.dvd_of_dvd_pow (n := 4) (by simpa using hn)
    exact hodd ((Nat.prime_two.eq_one_or_self_of_dvd p this).resolve_left hp.ne_one)
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [frey_c4_exact] at hc4
  rw [frey_disc_exact] at hΔ
  have hquad : (p : ℤ) ∣ (A ^ 2 + A * B + B ^ 2) := (hpi.dvd_or_dvd hc4).resolve_left hp_not16
  have hsq : (p : ℤ) ∣ (A * B * (A + B)) ^ 2 := (hpi.dvd_or_dvd hΔ).resolve_left hp_not16
  have hprod : (p : ℤ) ∣ A * B * (A + B) := hpi.dvd_of_dvd_pow hsq
  have hpA_hpB : (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B := by
    rcases hpi.dvd_or_dvd hprod with hAB | hC
    · rcases hpi.dvd_or_dvd hAB with hA | hB
      · have hB2 : (p : ℤ) ∣ B ^ 2 := by
          have : B ^ 2 = (A ^ 2 + A * B + B ^ 2) - A * (A + B) := by ring
          rw [this]; exact dvd_sub hquad (dvd_mul_of_dvd_left hA _)
        exact ⟨hA, hpi.dvd_of_dvd_pow hB2⟩
      · have hA2 : (p : ℤ) ∣ A ^ 2 := by
          have : A ^ 2 = (A ^ 2 + A * B + B ^ 2) - B * (A + B) := by ring
          rw [this]; exact dvd_sub hquad (dvd_mul_of_dvd_left hB _)
        exact ⟨hpi.dvd_of_dvd_pow hA2, hB⟩
    · have hAB : (p : ℤ) ∣ A * B := by
        have : A * B = (A + B) ^ 2 - (A ^ 2 + A * B + B ^ 2) := by ring
        rw [this]; exact dvd_sub (dvd_pow hC (by norm_num)) hquad
      rcases hpi.dvd_or_dvd hAB with hA | hB
      · exact ⟨hA, by have h := dvd_sub hC hA; rwa [add_sub_cancel_left] at h⟩
      · exact ⟨by have h := dvd_sub hC hB; rwa [add_sub_cancel_right] at h, hB⟩
  have hdiv1 : p ∣ Int.gcd A B := Int.dvd_gcd hpA_hpB.1 hpA_hpB.2
  rw [hcop] at hdiv1
  exact hp.ne_one (Nat.eq_one_of_dvd_one hdiv1)

end FreyHellegouarch
