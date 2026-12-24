import Mathlib.Tactic

namespace ECDLP.R354

/--
RFC 9496 Ristretto255 coset-equality polynomial:
`ristrettoEq x1 y1 x2 y2 = (x1 * y2 - y1 * x2) * (y1 * y2 - x1 * x2)`.
-/
def ristrettoEq {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (x1 * y2 - y1 * x2) * (y1 * y2 - x1 * x2)

/--
Main theorem `ECDLP.R354.H2`: Completeness of the RFC 9496 Ristretto255 coset-equality
criterion over any `CommRing R`. For `(x1, y1) = (x, y)`, the product
`(x1 * y2 - y1 * x2) * (y1 * y2 - x1 * x2)` vanishes identically for all four
$4$-torsion coset representatives:
1. `(x2, y2) = (x, y)`
2. `(x2, y2) = (-x, -y)`
3. `(x2, y2) = (i * y, i * x)`
4. `(x2, y2) = (-i * y, -i * x)`
-/
theorem H2 {R : Type*} [CommRing R] (x y i : R) :
    (x * y - y * x) * (y * y - x * x) = 0 ∧
    (x * (-y) - y * (-x)) * (y * (-y) - x * (-x)) = 0 ∧
    (x * (i * x) - y * (i * y)) * (y * (i * x) - x * (i * y)) = 0 ∧
    (x * (-i * x) - y * (-i * y)) * (y * (-i * x) - x * (-i * y)) = 0 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/--
Equivalent form of `H2` phrased directly via `ristrettoEq`.
-/
theorem H2_ristrettoEq {R : Type*} [CommRing R] (x y i : R) :
    ristrettoEq x y x y = 0 ∧
    ristrettoEq x y (-x) (-y) = 0 ∧
    ristrettoEq x y (i * y) (i * x) = 0 ∧
    ristrettoEq x y (-i * y) (-i * x) = 0 := by
  unfold ristrettoEq
  exact H2 x y i

/--
Helper lemma (first factor): over any field `F` where `d` is a non-square (`∀ s, s^2 ≠ d`),
if two points `(x1, y1)` and `(x2, y2)` on `y^2 - x^2 = 1 + d * x^2 * y^2` satisfy
`x1 * y2 - y1 * x2 = 0`, then `(x2, y2) = (x1, y1)` or `(x2, y2) = (-x1, -y1)`.
-/
theorem ristretto_first_factor_sound {F : Type*} [Field F] (d x1 y1 x2 y2 : F)
    (hd : ∀ s : F, s ^ 2 ≠ d)
    (hE1 : y1 ^ 2 - x1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (hE2 : y2 ^ 2 - x2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (h1 : x1 * y2 - y1 * x2 = 0) :
    (x2 = x1 ∧ y2 = y1) ∨ (x2 = -x1 ∧ y2 = -y1) := by
  by_cases hx1 : x1 = 0
  · subst hx1
    have hy1_sq : y1 ^ 2 = 1 := by linear_combination hE1
    have hy1_ne : y1 ≠ 0 := by
      intro h0
      have : (0 : F) = 1 := by linear_combination hy1_sq - y1 * h0
      exact zero_ne_one this
    have hx2 : x2 = 0 := by
      have : y1 * x2 = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left hy1_ne
    subst hx2
    have hy2_sq : y2 ^ 2 = 1 := by linear_combination hE2
    have hdiff : (y2 - y1) * (y2 + y1) = 0 := by linear_combination hy2_sq - hy1_sq
    rcases mul_eq_zero.mp hdiff with hpos | hneg
    · left; exact ⟨rfl, sub_eq_zero.mp hpos⟩
    · right; exact ⟨by ring, eq_neg_of_add_eq_zero_left hneg⟩
  · set t : F := x2 / x1 with ht_def
    have hx2_eq : x2 = t * x1 := by
      rw [ht_def, div_mul_cancel₀ _ hx1]
    have hy2_eq : y2 = t * y1 := by
      have hmul : x1 * (y2 - t * y1) = 0 := by
        linear_combination h1 + y1 * hx2_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx1)
    have hfac : (t ^ 2 - 1) * (1 - d * (t * x1 * y1) ^ 2) = 0 := by
      rw [hx2_eq, hy2_eq] at hE2
      linear_combination hE2 - t ^ 2 * hE1
    rcases mul_eq_zero.mp hfac with ht2 | hd_sq
    · have htp : (t - 1) * (t + 1) = 0 := by linear_combination ht2
      rcases mul_eq_zero.mp htp with ht1 | htm1
      · have ht_val : t = 1 := sub_eq_zero.mp ht1
        left
        rw [ht_val, one_mul] at hx2_eq hy2_eq
        exact ⟨hx2_eq, hy2_eq⟩
      · have ht_val : t = -1 := eq_neg_of_add_eq_zero_left htm1
        right
        rw [ht_val] at hx2_eq hy2_eq
        exact ⟨by linear_combination hx2_eq, by linear_combination hy2_eq⟩
    · exfalso
      have hne : t * x1 * y1 ≠ 0 := by
        intro h0
        have h01 : (1 : F) = 0 := by
          linear_combination hd_sq + d * (t * x1 * y1) * h0
        exact one_ne_zero h01
      have hinv_sq : ((t * x1 * y1)⁻¹) ^ 2 = d := by
        have h1d : (t * x1 * y1) ^ 2 * d = 1 := by linear_combination -hd_sq
        calc
          ((t * x1 * y1)⁻¹) ^ 2 = ((t * x1 * y1) ^ 2)⁻¹ := by rw [inv_pow]
          _ = ((t * x1 * y1) ^ 2)⁻¹ * 1 := (mul_one _).symm
          _ = ((t * x1 * y1) ^ 2)⁻¹ * ((t * x1 * y1) ^ 2 * d) := by rw [h1d]
          _ = (((t * x1 * y1) ^ 2)⁻¹ * (t * x1 * y1) ^ 2) * d := by ring
          _ = 1 * d := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hne)]
          _ = d := one_mul d
      exact hd ((t * x1 * y1)⁻¹) hinv_sq

/--
Exact bidirectional soundness and completeness (`↔`) of the RFC 9496 Ristretto255
coset-equality criterion on `E_{-1, d} : y^2 - x^2 = 1 + d * x^2 * y^2` over any
field `F` with `i^2 = -1` and non-square `d` (such as Ed25519):
`ristrettoEq x1 y1 x2 y2 = 0` holds if and only if `(x2, y2)` is one of the four
$4$-torsion coset representatives of `(x1, y1)`.
-/
theorem ristretto_eq_iff_coset {F : Type*} [Field F] (d i x1 y1 x2 y2 : F)
    (hi : i ^ 2 = -1)
    (hd : ∀ s : F, s ^ 2 ≠ d)
    (hE1 : y1 ^ 2 - x1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (hE2 : y2 ^ 2 - x2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    ristrettoEq x1 y1 x2 y2 = 0 ↔
      (x2 = x1 ∧ y2 = y1) ∨
      (x2 = -x1 ∧ y2 = -y1) ∨
      (x2 = i * y1 ∧ y2 = i * x1) ∨
      (x2 = -i * y1 ∧ y2 = -i * x1) := by
  constructor
  · intro heq
    unfold ristrettoEq at heq
    rcases mul_eq_zero.mp heq with h1 | h2
    · rcases ristretto_first_factor_sound d x1 y1 x2 y2 hd hE1 hE2 h1 with hpos | hneg
      · exact Or.inl hpos
      · exact Or.inr (Or.inl hneg)
    · have hE2' : (i * x2) ^ 2 - (i * y2) ^ 2 = 1 + d * (i * y2) ^ 2 * (i * x2) ^ 2 := by
        linear_combination hE2 + (x2 ^ 2 - y2 ^ 2 - d * (i ^ 2 - 1) * x2 ^ 2 * y2 ^ 2) * hi
      have h1' : x1 * (i * x2) - y1 * (i * y2) = 0 := by
        linear_combination -i * h2
      rcases ristretto_first_factor_sound d x1 y1 (i * y2) (i * x2) hd hE1 hE2' h1' with
        ⟨hx, hy⟩ | ⟨hx, hy⟩
      · right; right; right
        constructor
        · linear_combination -i * hy + x2 * hi
        · linear_combination -i * hx + y2 * hi
      · right; right; left
        constructor
        · linear_combination -i * hy + x2 * hi
        · linear_combination -i * hx + y2 * hi
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rw [hx, hy]; exact (H2_ristrettoEq x1 y1 i).1
    · rw [hx, hy]; exact (H2_ristrettoEq x1 y1 i).2.1
    · rw [hx, hy]; exact (H2_ristrettoEq x1 y1 i).2.2.1
    · rw [hx, hy]; exact (H2_ristrettoEq x1 y1 i).2.2.2

/--
Inversion-free projective equivalence (RFC 9496 `EQUALS`):
for projective coordinates `(X1, Y1, Z1)` and `(X2, Y2, Z2)` with `Z1 ≠ 0`, `Z2 ≠ 0`,
`ristrettoEq X1 Y1 X2 Y2 = (Z1 * Z2)^2 * ristrettoEq (X1 / Z1) (Y1 / Z1) (X2 / Z2) (Y2 / Z2)`.
-/
theorem ristretto_eq_projective_scaling {F : Type*} [Field F]
    (X1 Y1 Z1 X2 Y2 Z2 : F) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) :
    ristrettoEq X1 Y1 X2 Y2 =
      (Z1 * Z2) ^ 2 * ristrettoEq (X1 / Z1) (Y1 / Z1) (X2 / Z2) (Y2 / Z2) := by
  unfold ristrettoEq
  field_simp [hZ1, hZ2]

end ECDLP.R354
