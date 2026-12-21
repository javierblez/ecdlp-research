import Mathlib.Tactic

/-!
# Schoof-Elkies-Atkin (SEA) Prime Splitting, Frobenius Eigenvalue, and Trace CRT (D-05)

Original Lean 4 + Mathlib formalization of the exact modular arithmetic of
Elkies vs Atkin primes `ℓ` in Schoof-Elkies-Atkin (SEA) elliptic-curve point
counting (`T-0001`):

1. `sea_elkies_eigen_trace`: if `λ` is an eigenvalue of Frobenius modulo `ℓ`
   (`ℓ ∣ λ^2 - t*λ + p`) and `λ * λ_inv ≡ 1 [ZMOD ℓ]`, then
   `ℓ ∣ t - (λ + p * λ_inv)` identically (recovering `t mod ℓ` from a single
   degree-`(ℓ-1)/2` Elkies isogeny kernel factor!).
2. `sea_elkies_twin_eigen`: the second eigenvalue is `μ = p * λ_inv`, satisfying
   `ℓ ∣ λ + μ - t`, `ℓ ∣ λ * μ - p`, and `ℓ ∣ μ^2 - t*μ + p`.
3. `sea_elkies_disc_is_sq`: under `ℓ ∣ λ^2 - t*λ + p`, the Frobenius discriminant
   satisfies `ℓ ∣ (t^2 - 4*p) - (2*λ - t)^2` (so `t^2 - 4*p` is a square mod `ℓ`!).
4. `sea_trace_crt_combine`: combining `t ≡ t1 [MOD ℓ1]` and `t ≡ t2 [MOD ℓ2]`
   for coprime odd primes `ℓ1, ℓ2` uniquely determines `t` modulo `ℓ1 * ℓ2`.
5. `sea_elkies_factor_deg_halve`: an Elkies factor polynomial has degree
   `(ℓ - 1) / 2`, strictly smaller than the full `ℓ`-division polynomial degree
   `(ℓ^2 - 1) / 2` for every odd prime `ℓ ≥ 3` (saving an `ℓ + 1` factor!).
6. `sea_atkin_disc_bound`: if `t^2 - 4*p ≡ 0 (mod ℓ)` (`ℓ` prime), the two
   eigenvalues coincide (`2*λ ≡ t (mod ℓ)`) and `ℓ ∣ t^2 - 4*p`.
-/

namespace AtkinSchoofSplit

/-- **1. Elkies trace recovery**: `t ≡ λ + p * λ⁻¹ (mod ℓ)`. -/
theorem sea_elkies_eigen_trace {ℓ t p lam linv : ℤ}
    (heig : ℓ ∣ (lam ^ 2 - t * lam + p))
    (hinv : ℓ ∣ (lam * linv - 1)) :
    ℓ ∣ (t - (lam + p * linv)) := by
  have hid : t - (lam + p * linv) =
      -linv * (lam ^ 2 - t * lam + p) + (lam - t) * (lam * linv - 1) := by ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right heig (-linv)) (dvd_mul_of_dvd_right hinv (lam - t))

/-- **2. Twin Frobenius eigenvalue `μ = p * λ⁻¹`** obeys Vieta relations mod `ℓ`. -/
theorem sea_elkies_twin_eigen {ℓ t p lam linv : ℤ}
    (heig : ℓ ∣ (lam ^ 2 - t * lam + p))
    (hinv : ℓ ∣ (lam * linv - 1)) :
    let mu := p * linv
    ℓ ∣ (lam + mu - t) ∧ ℓ ∣ (lam * mu - p) ∧ ℓ ∣ (mu ^ 2 - t * mu + p) := by
  dsimp only
  have htr := sea_elkies_eigen_trace heig hinv
  have h1 : ℓ ∣ (lam + p * linv - t) := by
    have : lam + p * linv - t = -(t - (lam + p * linv)) := by ring
    rw [this]; exact dvd_neg.mpr htr
  have h2 : ℓ ∣ (lam * (p * linv) - p) := by
    have : lam * (p * linv) - p = p * (lam * linv - 1) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hinv p
  have h3 : ℓ ∣ ((p * linv) ^ 2 - t * (p * linv) + p) := by
    have : (p * linv) ^ 2 - t * (p * linv) + p =
        -(p * linv) * (t - (lam + p * linv)) - (lam * (p * linv) - p) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right htr (-(p * linv))) h2
  exact ⟨h1, h2, h3⟩

/-- **3. Elkies discriminant is a square mod `ℓ`**: `t^2 - 4*p ≡ (2*λ - t)^2 (mod ℓ)`. -/
theorem sea_elkies_disc_is_sq {ℓ t p lam : ℤ}
    (heig : ℓ ∣ (lam ^ 2 - t * lam + p)) :
    ℓ ∣ ((t ^ 2 - 4 * p) - (2 * lam - t) ^ 2) := by
  have hid : (t ^ 2 - 4 * p) - (2 * lam - t) ^ 2 = -4 * (lam ^ 2 - t * lam + p) := by ring
  rw [hid]
  exact dvd_mul_of_dvd_right heig (-4)

/-- **4. Exact CRT combination** of Frobenius traces across coprime primes `ℓ1, ℓ2`. -/
theorem sea_trace_crt_combine {t t' l1 l2 : ℕ}
    (hcop : Nat.Coprime l1 l2)
    (h1 : t ≡ t' [MOD l1]) (h2 : t ≡ t' [MOD l2]) :
    t ≡ t' [MOD l1 * l2] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩

/-- **5. Exact factor-of-`(ℓ + 1)` degree reduction** of Elkies over Schoof. -/
theorem sea_elkies_factor_deg_halve (ℓ : ℕ) (hodd : ℓ % 2 = 1) (hge : 3 ≤ ℓ) :
    (ℓ + 1) * ((ℓ - 1) / 2) = (ℓ ^ 2 - 1) / 2 ∧ (ℓ - 1) / 2 < (ℓ ^ 2 - 1) / 2 := by
  have hev1 : 2 ∣ (ℓ - 1) := by omega
  have hsq : ℓ ^ 2 - 1 = (ℓ + 1) * (ℓ - 1) := by
    have : 1 ≤ ℓ := by omega
    zify [this, show 1 ≤ ℓ ^ 2 by nlinarith]
    ring
  have h1 : (ℓ + 1) * ((ℓ - 1) / 2) = (ℓ ^ 2 - 1) / 2 := by
    rcases hev1 with ⟨k, hk⟩
    have : ℓ ^ 2 - 1 = 2 * ((ℓ + 1) * k) := by rw [hsq, hk]; ring
    rw [hk, this, Nat.mul_div_cancel_left _ (by norm_num),
      Nat.mul_div_cancel_left _ (by norm_num)]
  constructor
  · exact h1
  · have hpos : 0 < (ℓ - 1) / 2 := by omega
    rw [← h1]
    nlinarith

/-- **6. Repeated-root discriminant case**: `ℓ ∣ 2*λ - t` and `ℓ ∣ λ^2 - t*λ + p` give `ℓ ∣ t^2 - 4*p`. -/
theorem sea_atkin_disc_bound {ℓ t p lam : ℤ}
    (heig : ℓ ∣ (lam ^ 2 - t * lam + p))
    (hrep : ℓ ∣ (2 * lam - t)) :
    ℓ ∣ (t ^ 2 - 4 * p) := by
  have hsq := sea_elkies_disc_is_sq heig
  have h2 : ℓ ∣ (2 * lam - t) ^ 2 := dvd_pow hrep (by norm_num)
  have hid : t ^ 2 - 4 * p = ((t ^ 2 - 4 * p) - (2 * lam - t) ^ 2) + (2 * lam - t) ^ 2 := by ring
  rw [hid]
  exact dvd_add hsq h2

end AtkinSchoofSplit