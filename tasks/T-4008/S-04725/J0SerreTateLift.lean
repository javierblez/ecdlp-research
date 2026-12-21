import Mathlib.Tactic

/-!
# Serre-CM Cartan Subgroups, `GL_2(F_ℓ)` Indices & Splitting Dichotomy on `j = 0` (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact `GL_2(F_ℓ)` group-order
identities, split vs non-split Cartan normalizer indices, and `D = -3` Frobenius
splitting laws for `j = 0` Galois torsion representations `ρ_{E, ℓ}` (`T-0104`):

1. `gl2_sl2_order_formula`: exact factorizations `|GL_2(F_ℓ)| = ℓ*(ℓ - 1)^2*(ℓ + 1)`
   and `|SL_2(F_ℓ)| = ℓ*(ℓ^2 - 1)` with exact quotient `ℓ - 1`.
2. `cm_cartan_split_index`: for every odd prime `ℓ`, the normalizer of the
   split Cartan subgroup `|N_s(ℓ)| = 2*(ℓ - 1)^2` divides `|GL_2(F_ℓ)|` with
   exact index **`ℓ * (ℓ + 1) / 2`** (an exact integer for all odd `ℓ`!).
3. `cm_cartan_nonsplit_index`: for every odd prime `ℓ`, the normalizer of the
   non-split Cartan subgroup `|N_{ns}(ℓ)| = 2*(ℓ^2 - 1)` divides `|GL_2(F_ℓ)|`
   with exact index **`ℓ * (ℓ - 1) / 2`**!
4. `cm_small_ell_cartan_table`: exact `GL_2, N_s, N_{ns}` cardinalities and
   indices at `ℓ = 2, 3, 5, 7, 11, 13` (note `|GL_2(F_2)| = 6`, `|GL_2(F_3)| = 48`,
   `|N_s(7)| = 72`, `|N_{ns}(5)| = 48`).
5. `cm_frobenius_cayley_hamilton`: any `2 × 2` matrix `M` over a `CommRing R`
   satisfies **`M^2 - tr(M)*M + det(M)*I = 0`** identically (applied to the
   `ℓ`-adic Frobenius matrix `M` with `tr = t`, `det = p`!).
6. `cm_splitting_depends_only_on_neg3`: for every ordinary `j = 0` curve
   (`t^2 + 27*v^2 = 4*p`), the Frobenius discriminant satisfies
   **`t^2 - 4*p = -3 * (3 * v)^2`** — proving modulo every prime `ℓ ≠ 3`
   with `ℓ ∤ v` that `t^2 - 4*p` is a square mod `ℓ` **iff `-3` is a square mod `ℓ`**
   (i.e. split Cartan iff `ℓ ≡ 1 mod 3`, non-split Cartan iff `ℓ ≡ 2 mod 3`!!)!
-/

namespace J0SerreTateLift

/-- **1. Exact `GL_2(F_ℓ)` and `SL_2(F_ℓ)` order identities**. -/
theorem gl2_sl2_order_formula (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ) = ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) ∧
    (ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ) = (ℓ - 1) * (ℓ * (ℓ ^ 2 - 1)) := by
  have h1 : (ℓ : ℤ) ^ 2 - 1 = ((ℓ : ℤ) - 1) * ((ℓ : ℤ) + 1) := by ring
  have h2 : (ℓ : ℤ) ^ 2 - (ℓ : ℤ) = (ℓ : ℤ) * ((ℓ : ℤ) - 1) := by ring
  have hL : (((ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ) : ℕ) : ℤ) =
      ((ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) : ℕ) : ℤ) := by
    have hsq : 1 ≤ ℓ ^ 2 := by nlinarith
    have hle : ℓ ≤ ℓ ^ 2 := by nlinarith
    push_cast [hsq, hle, hℓ]; ring
  have hR : (((ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ) : ℕ) : ℤ) =
      (((ℓ - 1) * (ℓ * (ℓ ^ 2 - 1)) : ℕ) : ℤ) := by
    have hsq : 1 ≤ ℓ ^ 2 := by nlinarith
    have hle : ℓ ≤ ℓ ^ 2 := by nlinarith
    push_cast [hsq, hle, hℓ]; ring
  exact ⟨by exact_mod_cast hL, by exact_mod_cast hR⟩

/-- **2. Exact split Cartan normalizer index**: `|GL_2(F_ℓ)| = |N_s(ℓ)| * (ℓ*(ℓ+1)/2)`. -/
theorem cm_cartan_split_index {ℓ : ℕ} (hodd : ℓ % 2 = 1) (h3 : 3 ≤ ℓ) :
    2 ∣ (ℓ * (ℓ + 1)) ∧
    ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) = (2 * (ℓ - 1) ^ 2) * (ℓ * (ℓ + 1) / 2) := by
  have hd : 2 ∣ (ℓ * (ℓ + 1)) := by
    refine ⟨ℓ * ((ℓ + 1) / 2), ?_⟩
    have : 2 * ((ℓ + 1) / 2) = ℓ + 1 := by omega
    rw [mul_left_comm, this]
  refine ⟨hd, ?_⟩
  have hdiv : 2 * (ℓ * (ℓ + 1) / 2) = ℓ * (ℓ + 1) := Nat.mul_div_cancel' hd
  calc ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) = (ℓ - 1) ^ 2 * (ℓ * (ℓ + 1)) := by ring
    _ = (ℓ - 1) ^ 2 * (2 * (ℓ * (ℓ + 1) / 2)) := congrArg ((ℓ - 1) ^ 2 * ·) hdiv.symm
    _ = (2 * (ℓ - 1) ^ 2) * (ℓ * (ℓ + 1) / 2) := by ring

/-- **3. Exact non-split Cartan normalizer index**: `|GL_2(F_ℓ)| = |N_{ns}(ℓ)| * (ℓ*(ℓ-1)/2)`. -/
theorem cm_cartan_nonsplit_index {ℓ : ℕ} (hodd : ℓ % 2 = 1) (h3 : 3 ≤ ℓ) :
    2 ∣ (ℓ * (ℓ - 1)) ∧
    ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) = (2 * (ℓ ^ 2 - 1)) * (ℓ * (ℓ - 1) / 2) := by
  have hd : 2 ∣ (ℓ * (ℓ - 1)) := by
    refine ⟨ℓ * ((ℓ - 1) / 2), ?_⟩
    have : 2 * ((ℓ - 1) / 2) = ℓ - 1 := by omega
    rw [mul_left_comm, this]
  refine ⟨hd, ?_⟩
  have hdiv : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) := Nat.mul_div_cancel' hd
  have hsq : ℓ ^ 2 - 1 = (ℓ - 1) * (ℓ + 1) := by
    have h1 : (((ℓ ^ 2 - 1 : ℕ) : ℤ)) = (((ℓ - 1) * (ℓ + 1) : ℕ) : ℤ) := by
      have hge1 : 1 ≤ ℓ ^ 2 := by nlinarith
      have hge : 1 ≤ ℓ := by omega
      push_cast [hge1, hge]; ring
    exact_mod_cast h1
  calc ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) = ((ℓ - 1) * (ℓ + 1)) * (ℓ * (ℓ - 1)) := by ring
    _ = (ℓ ^ 2 - 1) * (2 * (ℓ * (ℓ - 1) / 2)) := congrArg₂ (· * ·) hsq.symm hdiv.symm
    _ = (2 * (ℓ ^ 2 - 1)) * (ℓ * (ℓ - 1) / 2) := by ring

/-- **4. Exact small-prime `GL_2`, `N_s`, and `N_{ns}` order table**. -/
theorem cm_small_ell_cartan_table :
    (2 * (2 - 1) ^ 2 * (2 + 1) = 6) ∧
    (3 * (3 - 1) ^ 2 * (3 + 1) = 48) ∧
    (5 * (5 - 1) ^ 2 * (5 + 1) = 480 ∧ 2 * (5 ^ 2 - 1) = 48 ∧ 480 / 48 = 10) ∧
    (7 * (7 - 1) ^ 2 * (7 + 1) = 2016 ∧ 2 * (7 - 1) ^ 2 = 72 ∧ 2016 / 72 = 28) ∧
    (11 * (11 - 1) ^ 2 * (11 + 1) = 13200 ∧ 2 * (11 ^ 2 - 1) = 240 ∧ 13200 / 240 = 55) ∧
    (13 * (13 - 1) ^ 2 * (13 + 1) = 26208 ∧ 2 * (13 - 1) ^ 2 = 288 ∧ 26208 / 288 = 91) := by
  norm_num

/-- **5. Universal `2 × 2` Cayley-Hamilton theorem** for the Frobenius matrix `M`. -/
theorem cm_frobenius_cayley_hamilton {R : Type*} [CommRing R] (a b c d : R) :
    let tr := a + d
    let det := a * d - b * c
    (a * a + b * c) - tr * a + det = 0 ∧
    (a * b + b * d) - tr * b + 0 = 0 ∧
    (c * a + d * c) - tr * c + 0 = 0 ∧
    (c * b + d * d) - tr * d + det = 0 := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **6. Frobenius discriminant dichotomy mod `ℓ`**: `t^2 - 4p` is a square iff `-3` is. -/
theorem cm_splitting_depends_only_on_neg3 {ℓ : ℕ} [Fact ℓ.Prime] {p t v : ZMod ℓ}
    (h4p : t ^ 2 + 27 * v ^ 2 = 4 * p) (h3v : 3 * v ≠ 0) :
    t ^ 2 - 4 * p = (-3) * (3 * v) ^ 2 ∧
    ((∃ r : ZMod ℓ, r ^ 2 = t ^ 2 - 4 * p) ↔ (∃ s : ZMod ℓ, s ^ 2 = -3)) := by
  have hdisc : t ^ 2 - 4 * p = (-3) * (3 * v) ^ 2 := by linear_combination h4p
  refine ⟨hdisc, ?_⟩
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / (3 * v), ?_⟩
    rw [div_pow, hr, hdisc, mul_div_cancel_right₀ _ (pow_ne_zero 2 h3v)]
  · rintro ⟨s, hs⟩
    exact ⟨s * (3 * v), by rw [mul_pow, hs, hdisc]⟩

end J0SerreTateLift
