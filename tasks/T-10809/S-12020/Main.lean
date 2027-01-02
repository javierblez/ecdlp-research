import Mathlib.Tactic

namespace ECDLP
namespace Velu

variable {K : Type*} [Field K]

/-- Non-vanishing of the Velu 2-isogenous curve discriminant
`Delta_E' = 256 B (A^2 - 4B)^2` from `Delta_E = 16 B^2 (A^2 - 4B) != 0`
and `char K != 2`. -/
theorem discr_E'_ne_zero (A B : K) (hchar2 : (2 : K) ≠ 0)
    (hΔ : 16 * B ^ 2 * (A ^ 2 - 4 * B) ≠ 0) :
    256 * B * (A ^ 2 - 4 * B) ^ 2 ≠ 0 := by
  have hB2 : B ^ 2 ≠ 0 := by
    intro h
    apply hΔ
    rw [h]; ring
  have hB : B ≠ 0 := by
    intro h; exact hB2 (by rw [h]; ring)
  have hA4 : A ^ 2 - 4 * B ≠ 0 := by
    intro h
    apply hΔ
    rw [h]; ring
  have h256 : (256 : K) ≠ 0 := by
    have : (256 : K) = 2 ^ 8 := by norm_num
    rw [this]
    exact pow_ne_zero 8 hchar2
  exact mul_ne_zero (mul_ne_zero h256 hB) (pow_ne_zero 2 hA4)

/-- V\'elu 2-isogeny x-coordinate. -/
def phiX (A B x : K) : K := (x ^ 2 + A * x + B) / x

/-- V\'elu 2-isogeny y-coordinate. -/
def phiY (B x y : K) : K := y * (x ^ 2 - B) / x ^ 2

/-- Dual 2-isogeny x-coordinate. -/
def hatX (A B X : K) : K := (X ^ 2 - 2 * A * X + A ^ 2 - 4 * B) / (4 * X)

/-- Dual 2-isogeny y-coordinate. -/
def hatY (A B X Y : K) : K := Y * (X ^ 2 - A ^ 2 + 4 * B) / (8 * X ^ 2)

/-- (2) `phi` maps affine points of `E : y^2 = x^3 + A x^2 + B x` with
`x != 0` onto `E' : Y^2 = X^3 - 2A X^2 + (A^2 - 4B) X`. -/
theorem phi_maps_curve (A B x y : K) (hx : x ≠ 0)
    (h : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    (phiY B x y) ^ 2 = (phiX A B x) ^ 3 - 2 * A * (phiX A B x) ^ 2 +
      (A ^ 2 - 4 * B) * phiX A B x := by
  simp only [phiX, phiY]
  field_simp [hx]
  ring_nf at h ⊢
  rw [h]
  ring

/-- (3) `hat phi` maps affine points of `E'` with `X != 0` back to `E`
when `char K != 2`. -/
theorem hat_phi_maps_curve (A B X Y : K) (hX : X ≠ 0)
    (hchar2 : (2 : K) ≠ 0)
    (h : Y ^ 2 = X ^ 3 - 2 * A * X ^ 2 + (A ^ 2 - 4 * B) * X) :
    (hatY A B X Y) ^ 2 = (hatX A B X) ^ 3 + A * (hatX A B X) ^ 2 +
      B * hatX A B X := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 hchar2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 hchar2
  simp only [hatX, hatY]
  field_simp [hX, h4, h8]
  ring_nf at h ⊢
  rw [h]
  ring

/-- The numerator `x^2 + A x + B` of `phiX` is nonzero for nonzero `y` on
`E`. -/
lemma phi_num_ne_zero (A B x y : K) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    x ^ 2 + A * x + B ≠ 0 := by
  intro hnum
  have hy2 : y ^ 2 = 0 := by
    rw [h]
    calc
      x ^ 3 + A * x ^ 2 + B * x = x * (x ^ 2 + A * x + B) := by ring
      _ = 0 := by rw [hnum]; ring
  exact hy (sq_eq_zero_iff.mp hy2)

lemma phiX_ne_zero (A B x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    phiX A B x ≠ 0 :=
  div_ne_zero (phi_num_ne_zero A B x y hy h) hx

/-- (4a) Composition x-coordinate:
`hatX(phi(X)) = lambda^2 - A - 2x`. -/
theorem comp_x_eq_double_x (A B x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hchar2 : (2 : K) ≠ 0)
    (h : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    hatX A B (phiX A B x) =
      ((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - 2 * x := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 hchar2
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero hchar2 hy
  have hnum : x ^ 2 + A * x + B ≠ 0 := phi_num_ne_zero A B x y hy h
  have hnum' : x * (A + x) + B ≠ 0 := by convert hnum using 1; ring
  have hX' : (x * (A + x) + B) / x ≠ 0 := div_ne_zero hnum' hx
  simp only [hatX, phiX]
  field_simp [hx, hy, hchar2, h4, h2y, hX', hnum']
  ring_nf at h ⊢
  field_simp [hnum]
  rw [h]
  ring

/-- (4b) Composition y-coordinate:
`hatY(phi(x,y)) = lambda (x - x_2) - y`. -/
theorem comp_y_eq_double_y (A B x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hchar2 : (2 : K) ≠ 0)
    (h : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    hatY A B (phiX A B x) (phiY B x y) =
      ((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) *
        (x - (((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - 2 * x)) - y := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 hchar2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 hchar2
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero hchar2 hy
  have hnum : x ^ 2 + A * x + B ≠ 0 := phi_num_ne_zero A B x y hy h
  have hnum' : x * (A + x) + B ≠ 0 := by convert hnum using 1; ring
  have hnum'' : x * (x + A) + B ≠ 0 := by convert hnum using 1; ring
  have hX' : (x * (A + x) + B) / x ≠ 0 := div_ne_zero hnum' hx
  simp only [hatY, phiX, phiY]
  field_simp [hx, hy, hchar2, h4, h8, h2y, hX', hnum', hnum'']
  ring_nf at h ⊢
  have hy4 : y ^ 4 = (x ^ 3 + A * x ^ 2 + B * x) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, h]
    ring
  rw [hy4, h]
  ring

section GroupTransfer

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]

lemma nsmul_eq_zero_of_card_eq {r : ℕ} (hcard : Fintype.card G = r) (x : G) :
    r • x = 0 := by
  have hord : addOrderOf x ∣ r := by
    simpa [hcard] using (addOrderOf_dvd_card (x := x))
  exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp hord

lemma nsmul_cancel_of_coprime {r d : ℕ} (hr : Nat.Prime r)
    (hcard : Fintype.card G = r) (hcop : Nat.Coprime d r)
    {x y : G} (h : d • x = d • y) : x = y := by
  obtain ⟨e, _he_lt, he_mod⟩ :=
    Nat.exists_mul_mod_eq_one_of_coprime hcop hr.one_lt
  have hde_eq : d * e = r * (d * e / r) + 1 := by
    have hdm := Nat.div_add_mod (d * e) r
    rw [he_mod] at hdm
    omega
  have hrx : r • x = 0 := nsmul_eq_zero_of_card_eq hcard x
  have hry : r • y = 0 := nsmul_eq_zero_of_card_eq hcard y
  have hxfix : (d * e) • x = x := by
    rw [hde_eq, add_nsmul, one_nsmul]
    have hmul : (r * (d * e / r)) • x = 0 := by
      rw [mul_comm r (d * e / r), mul_smul, hrx, smul_zero]
    rw [hmul, zero_add]
  have hyfix : (d * e) • y = y := by
    rw [hde_eq, add_nsmul, one_nsmul]
    have hmul : (r * (d * e / r)) • y = 0 := by
      rw [mul_comm r (d * e / r), mul_smul, hry, smul_zero]
    rw [hmul, zero_add]
  have h1 : e • (d • x) = e • (d • y) := congrArg (fun z => e • z) h
  rw [← mul_smul, ← mul_smul] at h1
  have h1' : (d * e) • x = (d * e) • y := by
    simpa [mul_comm e d] using h1
  rw [hxfix, hyfix] at h1'
  exact h1'

/-- (5) Coprime-degree dual-isogeny ECDLP transfer: if
`hat phi (phi g) = d • g` with `gcd(d, r) = 1` and `|G| = r` prime,
then `phi` is injective and `Q = [n]P` iff `phi(Q) = [n] phi(P)` for every
integer scalar `n`. -/
theorem group_transfer_equiv {r d : ℕ} (hr : Nat.Prime r)
    (hcard : Fintype.card G = r) (hcop : Nat.Coprime d r)
    (phi : G →+ H) (phihat : H →+ G)
    (hcomp : ∀ g : G, phihat (phi g) = d • g) :
    Function.Injective phi ∧
      (∀ (n : ℤ) (P Q : G), Q = n • P ↔ phi Q = n • phi P) := by
  have hinj : Function.Injective phi := by
    intro g g' hgg
    have h1 : phihat (phi g) = phihat (phi g') := by rw [hgg]
    rw [hcomp, hcomp] at h1
    exact nsmul_cancel_of_coprime hr hcard hcop h1
  refine ⟨hinj, ?_⟩
  intro n P Q
  constructor
  · intro hQ
    rw [hQ]
    simp [map_zsmul]
  · intro h
    apply hinj
    rw [h]
    simp [map_zsmul]

end GroupTransfer

end Velu
end ECDLP
