import Mathlib.Tactic

/-!
# Eisenstein Integer `ℤ[ω]` Divisibility, Prime Norm Irreducibility, and Units (D-06)

Original Lean 4 + Mathlib formalization of the exact arithmetic divisibility
and irreducibility theorems in `ℤ[ω]` (`ω^2 + ω + 1 = 0`, `T-0104`):

1. `eis_dvd_norm_dvd`: if `u ∣ v` in `ℤ[ω]` (`v = u * w`), then `N(u) ∣ N(v)` in `ℤ`.
2. `eis_prime_norm_irreducible`: if `N(z) = p` with `p : ℕ` prime, then any
   factorization `z = u * v` in `ℤ[ω]` forces `N(u) = 1 ∨ N(v) = 1` (so `z` is
   irreducible in `ℤ[ω]`!).
3. `eis_unit_iff_has_inv`: `z` has a multiplicative inverse in `ℤ[ω]` iff `N(z) = 1`,
   with explicit inverse `conj(z)`!
4. `eis_bezout_from_norm`: if `z * w = (d, 0)` in `ℤ[ω]`, then `d` lies in the
   principal ideal `(z)` and `N(z) ∣ d^2`.
5. `eis_coprime_via_norm`: if `Nat.Coprime (N(u).natAbs) (N(v).natAbs)`, then any
   common divisor `g` of `u` and `v` in `ℤ[ω]` is a unit (`N(g) = 1`)!
6. `eis_conj_dvd_iff`: `u ∣ v ↔ conj(u) ∣ conj(v)` in `ℤ[ω]`.
-/

namespace J0EisensteinBezout

/-- Multiplication in `ℤ[ω]` (`ω^2 + ω + 1 = 0`). -/
def em (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Conjugation in `ℤ[ω]`. -/
def ec (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - x.2, -x.2)

/-- Norm `N(a + b*ω) = a^2 - a*b + b^2`. -/
def en (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

private lemma en_nonneg (x : ℤ × ℤ) : 0 ≤ en x := by
  unfold en; nlinarith [sq_nonneg (2 * x.1 - x.2), sq_nonneg x.2]

private lemma en_mul (x y : ℤ × ℤ) : en (em x y) = en x * en y := by
  unfold en em; ring

private lemma ec_mul (x y : ℤ × ℤ) : ec (em x y) = em (ec x) (ec y) := by
  unfold ec em; exact Prod.ext (by ring) (by ring)

private lemma ec_invol (x : ℤ × ℤ) : ec (ec x) = x := by
  unfold ec; exact Prod.ext (by ring) (by ring)

/-- **1. Norm divisibility**: `v = u * w ⇒ N(u) ∣ N(v)`. -/
theorem eis_dvd_norm_dvd {u v w : ℤ × ℤ} (h : v = em u w) :
    en u ∣ en v := by
  rw [h, en_mul]
  exact dvd_mul_right _ _

/-- **2. Prime-norm elements of `ℤ[ω]` are irreducible**. -/
theorem eis_prime_norm_irreducible {z u v : ℤ × ℤ} {p : ℕ}
    (hp : Nat.Prime p) (hn : en z = p) (hfac : z = em u v) :
    en u = 1 ∨ en v = 1 := by
  have hmul : en u * en v = p := by rw [← en_mul, ← hfac, hn]
  have hu0 : 0 ≤ en u := en_nonneg u
  have hv0 : 0 ≤ en v := en_nonneg v
  have hnat : (en u).toNat * (en v).toNat = p := by
    have : (((en u).toNat * (en v).toNat : ℕ) : ℤ) = (p : ℤ) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0, hmul]
    exact Int.ofNat.inj this
  have hdvd : (en u).toNat ∣ p := ⟨(en v).toNat, hnat.symm⟩
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · left; omega
  · right
    have hv1 : (en v).toNat = 1 := by
      rw [hp'] at hnat
      have hp_pos : 0 < p := hp.pos
      have : p * (en v).toNat = p * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    omega

/-- **3. Invertibility characterization**: `z` is a unit iff `N(z) = 1` (inverse = `conj(z)`). -/
theorem eis_unit_iff_has_inv (z : ℤ × ℤ) :
    (∃ w : ℤ × ℤ, em z w = (1, 0)) ↔ en z = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have hmul : en z * en w = 1 := by
      have := congr_arg en hw
      rw [en_mul] at this
      simpa [en] using this
    have hz0 := en_nonneg z
    have hw0 := en_nonneg w
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hz1, _⟩ | ⟨hz1, _⟩
    · exact hz1
    · omega
  · intro hn1
    refine ⟨ec z, ?_⟩
    unfold em ec
    have hid1 : z.1 * (z.1 - z.2) - z.2 * -z.2 = en z := by unfold en; ring
    have hid2 : z.1 * -z.2 + z.2 * (z.1 - z.2) - z.2 * -z.2 = 0 := by ring
    exact Prod.ext (by rw [hid1, hn1]) hid2

/-- **4. Norm relation for integer multiples** `z * w = (d, 0) ⇒ N(z) ∣ d^2`. -/
theorem eis_bezout_from_norm {z w : ℤ × ℤ} {d : ℤ} (h : em z w = (d, 0)) :
    en z ∣ d ^ 2 := by
  have hd : en z ∣ en (d, 0) := eis_dvd_norm_dvd h.symm
  simpa [en] using hd

/-- **5. Coprime norms guarantee only unit common divisors**. -/
theorem eis_coprime_via_norm {u v g w1 w2 : ℤ × ℤ}
    (hcop : Nat.Coprime (en u).toNat (en v).toNat)
    (hu : u = em g w1) (hv : v = em g w2) :
    en g = 1 := by
  have hg0 := en_nonneg g
  have hu0 := en_nonneg u
  have hv0 := en_nonneg v
  have hdu : (en g).toNat ∣ (en u).toNat := by
    have : (en g : ℤ) ∣ en u := eis_dvd_norm_dvd hu
    rw [← Int.toNat_of_nonneg hg0, ← Int.toNat_of_nonneg hu0] at this
    exact Int.ofNat_dvd.mp this
  have hdv : (en g).toNat ∣ (en v).toNat := by
    have : (en g : ℤ) ∣ en v := eis_dvd_norm_dvd hv
    rw [← Int.toNat_of_nonneg hg0, ← Int.toNat_of_nonneg hv0] at this
    exact Int.ofNat_dvd.mp this
  have h1 : (en g).toNat ∣ 1 := by
    rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hdu hdv
  have := Nat.eq_one_of_dvd_one h1
  omega

/-- **6. Conjugation preserves divisibility**: `v = u * w ↔ conj(v) = conj(u) * conj(w)`. -/
theorem eis_conj_dvd_iff (u v : ℤ × ℤ) :
    (∃ w, v = em u w) ↔ (∃ w, ec v = em (ec u) w) := by
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨ec w, ec_mul u w⟩
  · rintro ⟨w, hw⟩
    refine ⟨ec w, ?_⟩
    have := congr_arg ec hw
    rw [ec_invol, ec_mul, ec_invol] at this
    exact this

end J0EisensteinBezout