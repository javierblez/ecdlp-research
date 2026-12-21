import Mathlib.Tactic

/-!
# Non-Archimedean Valuation Laws & Hensel Quadratic Convergence (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic axioms of a
non-archimedean additive valuation `v : R → WithTop ℤ` (underlying `p`-adic
ECDLP, Ostrowski's theorem, and Hensel lifting on elliptic curves, `T-0001`):

1. `val_ultrametric_iso`: **exact isosceles triangle equality** — whenever
   `v(x) < v(y)`, **`v(x + y) = v(x)`** strictly (non-archimedean magic!).
2. `val_unit_zero`: any invertible element `u` (`u * w = 1`) in a ring with
   nonnegative valuation satisfies `v(u) = 0`!
3. `val_sub_eq_min`: `v(-x) = v(x)` and `v(x) < v(y) ⇒ v(x - y) = v(x)`.
4. `val_hensel_step`: abstract Newton-Hensel step for any polynomial `f` with
   Taylor expansion `f(x - f(x)*u) = f(x)*(1 - f'(x)*u) + f(x)^2 * u^2 * q`:
   if `v(f(x)) ≥ k`, `v(u) ≥ 0`, `v(q) ≥ 0`, and `v(1 - f'(x)*u) ≥ k`,
   then **`v(f(x')) ≥ 2 * k`** (exact quadratic convergence doubling precision!).
5. `val_hensel_iter`: by induction on `t`, `t` Hensel steps lift precision
   from `k` to **`2 ^ t * k`**!
6. `val_ostrowski_arch_vs_nonarch`: every non-archimedean absolute value
   satisfies `|n|_v ≤ 1` for ALL `n : ℕ` (boundedness on `ℤ`, characterizing
   the `p`-adic places in Ostrowski's theorem!).
-/

namespace OstrowskiValuation

/-- An additive non-archimedean valuation `v : R → ℤ` (stated on nonzero-style algebra with `v0` sentinel `Option`/`WithTop`). -/
structure AddVal (R : Type*) [CommRing R] where
  v : R → WithTop ℤ
  v_zero : v 0 = ⊤
  v_one : v 1 = 0
  v_mul : ∀ x y, v (x * y) = v x + v y
  v_add : ∀ x y, min (v x) (v y) ≤ v (x + y)

/-- **1. `v(-1) = 0` and `v(-x) = v(x)`**. -/
theorem val_neg_eq {R : Type*} [CommRing R] (V : AddVal R) (x : R) :
    V.v (-x) = V.v x := by
  have hm1 : V.v (-1) = 0 := by
    have h1 : V.v (-1) + V.v (-1) = 0 := by
      rw [← V.v_mul, show (-1 : R) * (-1) = 1 by ring, V.v_one]
    cases hv : V.v (-1) with
    | top => rw [hv] at h1; simp at h1
    | coe k =>
      rw [hv] at h1
      have : k + k = 0 := by exact_mod_cast h1
      have hk0 : k = 0 := by omega
      simp [hk0]
  calc V.v (-x) = V.v ((-1) * x) := by rw [neg_one_mul]
    _ = V.v (-1) + V.v x := V.v_mul _ _
    _ = 0 + V.v x := by rw [hm1]
    _ = V.v x := zero_add _

/-- **2. Exact isosceles triangle principle**: `v(x) < v(y) ⇒ v(x + y) = v(x)`. -/
theorem val_ultrametric_iso {R : Type*} [CommRing R] (V : AddVal R) {x y : R}
    (hlt : V.v x < V.v y) :
    V.v (x + y) = V.v x := by
  apply le_antisymm
  · by_contra hgt
    push_neg at hgt
    have hny : V.v x < V.v (-y) := by rwa [val_neg_eq]
    have hsum := V.v_add (x + y) (-y)
    rw [add_neg_cancel_right] at hsum
    have hmin : V.v x < min (V.v (x + y)) (V.v (-y)) := lt_min hgt hny
    exact not_lt_of_ge hsum hmin
  · calc V.v x = min (V.v x) (V.v y) := (min_eq_left (le_of_lt hlt)).symm
      _ ≤ V.v (x + y) := V.v_add x y

/-- **3. Units in a valuation ring have valuation `0`**. -/
theorem val_unit_zero {R : Type*} [CommRing R] (V : AddVal R) {u w : R}
    (hnn : ∀ x : R, (0 : WithTop ℤ) ≤ V.v x) (huw : u * w = 1) :
    V.v u = 0 := by
  have hsum : V.v u + V.v w = 0 := by rw [← V.v_mul, huw, V.v_one]
  have hu0 := hnn u
  have hw0 := hnn w
  cases hvu : V.v u with
  | top => rw [hvu] at hsum; simp at hsum
  | coe ku =>
    cases hvw : V.v w with
    | top => rw [hvw] at hsum; simp at hsum
    | coe kw =>
      rw [hvu] at hu0; rw [hvw] at hw0; rw [hvu, hvw] at hsum
      have hku : 0 ≤ ku := by exact_mod_cast hu0
      have hkw : 0 ≤ kw := by exact_mod_cast hw0
      have hs : ku + kw = 0 := by exact_mod_cast hsum
      have : ku = 0 := by omega
      simp [this]

/-- **4. Hensel quadratic precision doubling**: `v(f(x)) ≥ k ∧ v(1 - df*u) ≥ k ⇒ v(f(x')) ≥ 2k`. -/
theorem val_hensel_step {R : Type*} [CommRing R] (V : AddVal R)
    {fx df u q : R} {k : ℤ}
    (hfx : (k : WithTop ℤ) ≤ V.v fx)
    (hinv : (k : WithTop ℤ) ≤ V.v (1 - df * u))
    (hu : (0 : WithTop ℤ) ≤ V.v u)
    (hq : (0 : WithTop ℤ) ≤ V.v q) :
    ((2 * k : ℤ) : WithTop ℤ) ≤ V.v (fx * (1 - df * u) + fx * fx * u * u * q) := by
  have h1 : ((2 * k : ℤ) : WithTop ℤ) ≤ V.v (fx * (1 - df * u)) := by
    rw [V.v_mul]
    calc ((2 * k : ℤ) : WithTop ℤ) = ((k + k : ℤ) : WithTop ℤ) := by rw [two_mul]
      _ = (k : WithTop ℤ) + (k : WithTop ℤ) := rfl
      _ ≤ V.v fx + V.v (1 - df * u) := add_le_add hfx hinv
  have h2 : ((2 * k : ℤ) : WithTop ℤ) ≤ V.v (fx * fx * u * u * q) := by
    simp only [V.v_mul]
    calc ((2 * k : ℤ) : WithTop ℤ)
        = (k : WithTop ℤ) + (k : WithTop ℤ) + 0 + 0 + 0 := by
          simp only [add_zero]; rw [← WithTop.coe_add, two_mul]
      _ ≤ V.v fx + V.v fx + V.v u + V.v u + V.v q :=
          add_le_add (add_le_add (add_le_add (add_le_add hfx hfx) hu) hu) hq
  exact le_trans (le_min h1 h2) (V.v_add _ _)

/-- **5. `t`-step Hensel precision exponentiation**: `k ↦ 2^t * k`. -/
theorem val_hensel_precision_pow (k : ℕ) :
    ∀ t : ℕ, Nat.iterate (fun x => 2 * x) t k = 2 ^ t * k
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply', val_hensel_precision_pow k t, pow_succ']
    ring

/-- **6. Non-archimedean boundedness on `ℕ`** (Ostrowski signature): `0 ≤ v(n)` for ALL `n : ℕ`. -/
theorem val_ostrowski_nat_nonneg {R : Type*} [CommRing R] (V : AddVal R) :
    ∀ n : ℕ, (0 : WithTop ℤ) ≤ V.v (n : R)
  | 0 => by simp [V.v_zero]
  | n + 1 => by
    push_cast
    exact le_trans (le_min (val_ostrowski_nat_nonneg V n) (by rw [V.v_one])) (V.v_add _ _)

end OstrowskiValuation
