import Mathlib

namespace ECDLP.R1092

variable {K : Type*} [Field K]

/-- Short Weierstrass model over K: y^2 = x^3 + a*x + b. -/
def OnW (a b x y : K) : Prop := y ^ 2 = x ^ 3 + a * x + b

/-- Twist coefficients: the twist of y^2 = x^3 + a*x + b by d is
the model y^2 = x^3 + (a*d^2)*x + (b*d^3). -/
def twistA (a d : K) : K := a * d ^ 2
def twistB (b d : K) : K := b * d ^ 3

/-- If c * x = 0 and c is nonzero, then x = 0. -/
private lemma eq_zero_of_mul_eq_zero {K : Type*} [Field K] (c x : K) (hc : c ≠ 0) (h : c * x = 0) : x = 0 := by
  rcases (mul_eq_zero.mp h) with hc0 | hx
  · exact absurd hc0 hc
  · exact hx

theorem twist_coef (a b d : K) : twistA a d = a * d ^ 2 ∧ twistB b d = b * d ^ 3 := by
  constructor <;> rfl

theorem twist_iso (a b d u : K) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : twistA a d = a * u ^ 4 ∧ twistB b d = b * u ^ 6) : u ^ 2 = d := by
  rcases h with ⟨h1, h2⟩
  have h1' : a * d ^ 2 = a * u ^ 4 := by simpa [twistA] using h1
  have h2' : b * d ^ 3 = b * u ^ 6 := by simpa [twistB] using h2
  have hA : d ^ 2 = u ^ 4 := by
    have hsub : a * (d ^ 2 - u ^ 4) = 0 := by
      calc
        a * (d ^ 2 - u ^ 4) = a * d ^ 2 - a * u ^ 4 := by ring
        _ = 0 := by rw [h1']; ring
    have hdiff : d ^ 2 - u ^ 4 = 0 := eq_zero_of_mul_eq_zero a (d ^ 2 - u ^ 4) ha hsub
    exact sub_eq_zero.mp hdiff
  have hB : u ^ 6 = d ^ 3 := by
    have hsub : b * (u ^ 6 - d ^ 3) = 0 := by
      calc
        b * (u ^ 6 - d ^ 3) = b * u ^ 6 - b * d ^ 3 := by ring
        _ = 0 := by rw [h2']; ring
    have hdiff : u ^ 6 - d ^ 3 = 0 := eq_zero_of_mul_eq_zero b (u ^ 6 - d ^ 3) hb hsub
    exact sub_eq_zero.mp hdiff
  have hC : u ^ 6 = u ^ 2 * d ^ 2 := by
    rw [hA]
    ring
  have hD : d ^ 3 = u ^ 2 * d ^ 2 := by
    rw [← hB]
    exact hC
  have hE : d ^ 2 * (d - u ^ 2) = 0 := by
    calc
      d ^ 2 * (d - u ^ 2) = d ^ 3 - u ^ 2 * d ^ 2 := by ring
      _ = 0 := by rw [hD]; ring
  have hdu : d - u ^ 2 = 0 := eq_zero_of_mul_eq_zero (d ^ 2) (d - u ^ 2) (pow_ne_zero 2 hd) hE
  have hd_eq : d = u ^ 2 := sub_eq_zero.mp hdu
  exact hd_eq.symm

theorem no_hom_twist (a b d : K) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hns : ¬ ∃ w : K, w ≠ 0 ∧ w ^ 2 = d) :
    ¬ (∃ u : K, u ≠ 0 ∧ twistA a d = a * u ^ 4 ∧ twistB b d = b * u ^ 6) := by
  intro h
  rcases h with ⟨u, hrest⟩
  rcases hrest with ⟨hu, hAB⟩
  rcases hAB with ⟨h1, h2⟩
  have hcomb : twistA a d = a * u ^ 4 ∧ twistB b d = b * u ^ 6 := ⟨h1, h2⟩
  have h : u ^ 2 = d := twist_iso a b d u ha hb hd hcomb
  exact hns ⟨u, ⟨hu, h⟩⟩

end ECDLP.R1092
