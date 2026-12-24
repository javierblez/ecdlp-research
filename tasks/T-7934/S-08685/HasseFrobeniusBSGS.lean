import Mathlib

namespace ECDLP.HasseFrobeniusBSGS

/-- Lucas-Frobenius trace recurrence `t_0 = 2`, `t_1 = t`, `t_{m+2} = t * t_{m+1} - p * t_m`. -/
def frobTrace (p t : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | m + 2 => t * frobTrace p t (m + 1) - p * frobTrace p t m

/-- Extension-field group order `#E(F_{p^m}) = p^m + 1 - t_m`. -/
def extOrder (p t : ℤ) (m : ℕ) : ℤ :=
  p ^ m + 1 - frobTrace p t m

/-- Quadratic twist order `#E'(F_p) = p + 1 + t`. -/
def twistOrder (p t : ℤ) : ℤ :=
  p + 1 + t

theorem frobTrace_zero (p t : ℤ) : frobTrace p t 0 = 2 := rfl

theorem frobTrace_one (p t : ℤ) : frobTrace p t 1 = t := rfl

theorem frobTrace_two (p t : ℤ) : frobTrace p t 2 = t ^ 2 - 2 * p := by
  simp [frobTrace]
  ring

theorem frobTrace_three (p t : ℤ) : frobTrace p t 3 = t ^ 3 - 3 * p * t := by
  simp [frobTrace]
  ring

theorem frobTrace_four (p t : ℤ) :
    frobTrace p t 4 = t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2 := by
  simp [frobTrace]
  ring

theorem extOrder_one (p t : ℤ) : extOrder p t 1 = p + 1 - t := by
  simp [extOrder, frobTrace]

theorem extOrder_two_eq_curve_mul_twist (p t : ℤ) :
    extOrder p t 2 = extOrder p t 1 * twistOrder p t := by
  simp [extOrder, twistOrder, frobTrace]
  ring

theorem extOrder_three_factor (p t : ℤ) :
    extOrder p t 3 = extOrder p t 1 * (p ^ 2 + (t - 1) * p + t ^ 2 + t + 1) := by
  simp [extOrder, frobTrace]
  ring

theorem extOrder_one_dvd_two (p t : ℤ) : extOrder p t 1 ∣ extOrder p t 2 :=
  ⟨twistOrder p t, extOrder_two_eq_curve_mul_twist p t⟩

theorem extOrder_one_dvd_three (p t : ℤ) : extOrder p t 1 ∣ extOrder p t 3 :=
  ⟨p ^ 2 + (t - 1) * p + t ^ 2 + t + 1, extOrder_three_factor p t⟩

theorem extOrder_four_factor (p t : ℤ) :
    extOrder p t 4 = extOrder p t 2 * (p ^ 2 + 1 + frobTrace p t 2) := by
  simp [extOrder, frobTrace]
  ring

theorem extOrder_two_dvd_four (p t : ℤ) : extOrder p t 2 ∣ extOrder p t 4 :=
  ⟨p ^ 2 + 1 + frobTrace p t 2, extOrder_four_factor p t⟩

theorem extOrder_one_dvd_four (p t : ℤ) : extOrder p t 1 ∣ extOrder p t 4 :=
  dvd_trans (extOrder_one_dvd_two p t) (extOrder_two_dvd_four p t)

/-- Hasse bound implies positivity of both `#E(F_p)` and `#E'(F_p)` for `p >= 2`. -/
theorem hasse_orders_pos {p t : ℤ} (hp : 2 ≤ p) (hHasse : t ^ 2 ≤ 4 * p) :
    0 < extOrder p t 1 ∧ 0 < twistOrder p t := by
  have hsq : t ^ 2 < (p + 1) ^ 2 := by nlinarith
  have habs : |t| < p + 1 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have hlt := abs_lt.mp habs
  constructor
  · simp [extOrder, frobTrace]; linarith
  · simp [twistOrder]; linarith

/-- Under Hasse's bound `t^2 <= 4p`, `(p - 1)^2 <= #E(F_p) * #E'(F_p) <= (p + 1)^2`. -/
theorem hasse_twist_product_bounds {p t : ℤ} (hHasse : t ^ 2 ≤ 4 * p) :
    (p - 1) ^ 2 ≤ extOrder p t 1 * twistOrder p t ∧
    extOrder p t 1 * twistOrder p t ≤ (p + 1) ^ 2 := by
  have hprod : extOrder p t 1 * twistOrder p t = (p + 1) ^ 2 - t ^ 2 := by
    simp [extOrder, twistOrder, frobTrace]
    ring
  rw [hprod]
  constructor
  · linarith
  · nlinarith [sq_nonneg t]

/-- Mestre's Hasse-interval uniqueness criterion: if a positive integer `M > 2 * B` divides
    two candidate group orders `n1, n2` inside `[p + 1 - B, p + 1 + B]`, then `n1 = n2`. -/
theorem mestre_hasse_unique_multiple {p B M n1 n2 : ℤ}
    (h1lo : p + 1 - B ≤ n1) (h1hi : n1 ≤ p + 1 + B)
    (h2lo : p + 1 - B ≤ n2) (h2hi : n2 ≤ p + 1 + B)
    (hM : 2 * B < M) (hd1 : M ∣ n1) (hd2 : M ∣ n2) :
    n1 = n2 := by
  have hd : M ∣ (n1 - n2) := dvd_sub hd1 hd2
  rcases hd with ⟨k, hk⟩
  have hMpos : 0 < M := by linarith
  have hdiff_le : n1 - n2 ≤ 2 * B := by linarith
  have hdiff_ge : -(2 * B) ≤ n1 - n2 := by linarith
  have hk_lt : k < 1 := by nlinarith
  have hk_gt : -1 < k := by nlinarith
  have hk0 : k = 0 := by omega
  subst hk0
  linarith

/-- Shanks-Mestre BSGS collision soundness in any `AddCommGroup`:
    a match `(p + 1 + i * s) • P = j • P` yields an exact annihilating scalar
    `m = p + 1 + i * s - j` with `m • P = 0`. -/
theorem mestre_bsgs_collision_annihilates {G : Type*} [AddCommGroup G]
    (P : G) (p i s j : ℤ)
    (hcol : (p + 1 + i * s) • P = j • P) :
    (p + 1 + i * s - j) • P = 0 := by
  rw [sub_zsmul, hcol, add_neg_cancel]

/-- Signed-match (`x`-coordinate match) variant: if `(p + 1 + i * s) • P = -(j • P)`,
    then `(p + 1 + i * s + j) • P = 0`. -/
theorem mestre_bsgs_neg_collision_annihilates {G : Type*} [AddCommGroup G]
    (P : G) (p i s j : ℤ)
    (hcol : (p + 1 + i * s) • P = -(j • P)) :
    (p + 1 + i * s + j) • P = 0 := by
  rw [add_zsmul, hcol, neg_add_cancel]

/-- Exact divisibility of the annihilating candidate by `addOrderOf P`. -/
theorem mestre_order_dvd_candidate {G : Type*} [AddCommGroup G]
    (P : G) (m : ℤ) (hm : m • P = 0) :
    (addOrderOf P : ℤ) ∣ m :=
  addOrderOf_dvd_iff_zsmul_eq_zero.mpr hm

/-- Completeness of the `O(p^{1/4})` BSGS search grid over `[-B, B]`:
    for any step size `s >= 1` and radius `B >= 0`, every integer `t ∈ [-B, B]`
    admits `i, j` with `0 ≤ j < s`, `-((B + s - 1) / s) ≤ i ≤ (B + s - 1) / s`,
    and `p + 1 - t = p + 1 + i * s - j` (equivalently `t = j - i * s`). -/
theorem mestre_bsgs_grid_coverage {B s t : ℤ}
    (hs : 1 ≤ s) (htlo : -B ≤ t) (hthi : t ≤ B) :
    ∃ i j : ℤ,
      0 ≤ j ∧ j < s ∧
      -(B / s + 1) ≤ i ∧ i ≤ B / s + 1 ∧
      t = j - i * s := by
  refine ⟨-(t / s), t % s, Int.emod_nonneg t (by omega),
    Int.emod_lt_of_pos t (by omega), ?_, ?_, ?_⟩
  · have h1 : t / s ≤ B / s := Int.ediv_le_ediv (by omega) (by omega)
    omega
  · have h2 : (-B) / s ≤ t / s := Int.ediv_le_ediv (by omega) (by omega)
    have h3 : -(B / s + 1) ≤ (-B) / s := by
      have hdiv := Int.mul_ediv_add_emod (-B) s
      have hrem_nonneg : 0 ≤ (-B) % s := Int.emod_nonneg (-B) (by omega)
      have hrem_lt : (-B) % s < s := Int.emod_lt_of_pos (-B) (by omega)
      have hBdiv := Int.mul_ediv_add_emod B s
      have hBrem_nonneg : 0 ≤ B % s := Int.emod_nonneg B (by omega)
      have hBrem_lt : B % s < s := Int.emod_lt_of_pos B (by omega)
      nlinarith
    omega
  · have hdiv := Int.mul_ediv_add_emod t s
    linarith

/-- Curve-twist trace duality: knowing `n' = p + 1 + t` uniquely fixes `n = 2*(p+1) - n'`. -/
theorem curve_twist_order_sum (p t : ℤ) :
    extOrder p t 1 + twistOrder p t = 2 * (p + 1) := by
  simp [extOrder, twistOrder, frobTrace]
  ring

end ECDLP.HasseFrobeniusBSGS
