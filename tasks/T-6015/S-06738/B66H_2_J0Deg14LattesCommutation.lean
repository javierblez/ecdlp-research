import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B66H_2

def lin7 {F : Type*} [CommRing F] (ω t : F) : F :=
  (2 - ω) * t - 4 * (1 + ω)

def quad7 {F : Type*} [CommRing F] (ω t : F) : F :=
  t ^ 2 + (44 + 48 * ω) * t + (16 + 48 * ω)

def cubF3 {F : Type*} [CommRing F] (ω t : F) : F :=
  t ^ 3 - (96 + 108 * ω) * t ^ 2 + (48 - 432 * ω) * t + 64

def quadL2Num {F : Type*} [CommRing F] (ω t : F) : F :=
  t ^ 2 * (t - 8) ^ 6 + 64 * (44 + 48 * ω) * t * (t - 8) ^ 3 * (t + 1) ^ 3 +
    4096 * (16 + 48 * ω) * (t + 1) ^ 6

def lattes2 {F : Type*} [Field F] (t : F) : F :=
  t * (t - 8) ^ 3 / (64 * (t + 1) ^ 3)

def lattes7 {F : Type*} [Field F] (ω t : F) : F :=
  t * (quad7 ω t) ^ 3 / (lin7 ω t) ^ 6

/-- `j = 0` `G_3`-Quotient (`t = x^3 / b`) Degree-14 Lattès Commutation `L_{2-ω} ∘ L_2 = L_2 ∘ L_{2-ω}`
    and Conjugate Dual `[3 + ω]` over ANY `Field F` (`char ≠ 2`, `ω^2 + ω + 1 = 0`). -/
theorem j0_deg14_lattes_commutation_and_dual {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    (∀ t : F,
      (2 - ω) * t * (t - 8) ^ 3 - 256 * (1 + ω) * (t + 1) ^ 3 = lin7 ω t * cubF3 ω t ∧
      t * (quad7 ω t) ^ 3 + (lin7 ω t) ^ 6 = (t + 1) * (cubF3 ω t) ^ 2 ∧
      quad7 ω t * (t * (quad7 ω t) ^ 3 - 8 * (lin7 ω t) ^ 6) = (t - 8) * quadL2Num ω t) ∧
    (∀ t : F, t + 1 ≠ 0 → lin7 ω t ≠ 0 → cubF3 ω t ≠ 0 →
      lattes7 ω (lattes2 t) =
        t * (t - 8) ^ 3 * (quadL2Num ω t) ^ 3 / (64 * (t + 1) ^ 3 * (lin7 ω t) ^ 6 * (cubF3 ω t) ^ 6) ∧
      lattes2 (lattes7 ω t) =
        t * (t - 8) ^ 3 * (quadL2Num ω t) ^ 3 / (64 * (t + 1) ^ 3 * (lin7 ω t) ^ 6 * (cubF3 ω t) ^ 6) ∧
      lattes7 ω (lattes2 t) = lattes2 (lattes7 ω t)) ∧
    (∀ t : F, t + 1 ≠ 0 → lin7 (-1 - ω) t ≠ 0 → cubF3 (-1 - ω) t ≠ 0 →
      lattes7 (-1 - ω) (lattes2 t) = lattes2 (lattes7 (-1 - ω) t)) := by
  have h64 : (64 : F) ≠ 0 := by
    have : (64 : F) = 2 ^ 6 := by ring
    rw [this]; exact pow_ne_zero 6 h2
  have h4096 : (4096 : F) ≠ 0 := by
    have : (4096 : F) = 64 ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 h64
  have hcore : ∀ (w : F), w ^ 2 + w + 1 = 0 →
      (∀ t : F,
        (2 - w) * t * (t - 8) ^ 3 - 256 * (1 + w) * (t + 1) ^ 3 = lin7 w t * cubF3 w t ∧
        t * (quad7 w t) ^ 3 + (lin7 w t) ^ 6 = (t + 1) * (cubF3 w t) ^ 2 ∧
        quad7 w t * (t * (quad7 w t) ^ 3 - 8 * (lin7 w t) ^ 6) = (t - 8) * quadL2Num w t) ∧
      (∀ t : F, t + 1 ≠ 0 → lin7 w t ≠ 0 → cubF3 w t ≠ 0 →
        lattes7 w (lattes2 t) =
          t * (t - 8) ^ 3 * (quadL2Num w t) ^ 3 / (64 * (t + 1) ^ 3 * (lin7 w t) ^ 6 * (cubF3 w t) ^ 6) ∧
        lattes2 (lattes7 w t) =
          t * (t - 8) ^ 3 * (quadL2Num w t) ^ 3 / (64 * (t + 1) ^ 3 * (lin7 w t) ^ 6 * (cubF3 w t) ^ 6) ∧
        lattes7 w (lattes2 t) = lattes2 (lattes7 w t)) := by
    intro w hw
    have hw2 : w ^ 2 = -w - 1 := by
      calc w ^ 2 = (w ^ 2 + w + 1) - w - 1 := by ring
        _ = -w - 1 := by rw [hw]; ring
    have hw3 : w ^ 3 = 1 := by
      calc w ^ 3 = w * w ^ 2 := by ring
        _ = w * (-w - 1) := by rw [hw2]
        _ = -(w ^ 2 + w + 1) + 1 := by ring
        _ = 1 := by rw [hw]; ring
    have hw4 : w ^ 4 = w := by calc w ^ 4 = w ^ 3 * w := by ring
      _ = w := by rw [hw3, one_mul]
    have hw5 : w ^ 5 = -w - 1 := by calc w ^ 5 = w ^ 3 * w ^ 2 := by ring
      _ = -w - 1 := by rw [hw3, one_mul, hw2]
    have hw6 : w ^ 6 = 1 := by calc w ^ 6 = (w ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hw3, one_pow]
    have hfac1 : ∀ t : F, (2 - w) * t * (t - 8) ^ 3 - 256 * (1 + w) * (t + 1) ^ 3 = lin7 w t * cubF3 w t := by
      intro t; unfold lin7 cubF3
      ring_nf; simp only [hw2]; ring
    have hfac2 : ∀ t : F, t * (quad7 w t) ^ 3 + (lin7 w t) ^ 6 = (t + 1) * (cubF3 w t) ^ 2 := by
      intro t; unfold lin7 quad7 cubF3
      ring_nf; simp only [hw6, hw5, hw4, hw3, hw2]; ring
    have hfac3 : ∀ t : F, quad7 w t * (t * (quad7 w t) ^ 3 - 8 * (lin7 w t) ^ 6) = (t - 8) * quadL2Num w t := by
      intro t; unfold lin7 quad7 quadL2Num
      have hw7 : w ^ 7 = w := by calc w ^ 7 = w ^ 6 * w := by ring
        _ = w := by rw [hw6, one_mul]
      ring_nf; simp only [hw7, hw6, hw5, hw4, hw3, hw2]; ring
    refine ⟨fun t => ⟨hfac1 t, hfac2 t, hfac3 t⟩, ?_⟩
    intro t ht1 hL hF3
    have hlin_l2 : lin7 w (lattes2 t) = lin7 w t * cubF3 w t / (64 * (t + 1) ^ 3) := by
      unfold lin7 lattes2
      field_simp [h64, ht1]
      have hf := hfac1 t
      unfold lin7 cubF3 at hf
      calc _ = (2 - w) * t * (t - 8) ^ 3 - 256 * (1 + w) * (t + 1) ^ 3 := by ring
        _ = ((2 - w) * t - 4 * (1 + w)) * (t ^ 3 - (96 + 108 * w) * t ^ 2 + (48 - 432 * w) * t + 64) := hf
    have hquad_l2 : quad7 w (lattes2 t) = quadL2Num w t / (4096 * (t + 1) ^ 6) := by
      unfold quad7 lattes2 quadL2Num
      have hsq : (4096 : F) = 64 ^ 2 := by ring
      rw [hsq]
      field_simp [h64, ht1]
    have hL7_p1 : lattes7 w t + 1 = (t + 1) * (cubF3 w t) ^ 2 / (lin7 w t) ^ 6 := by
      unfold lattes7
      field_simp [hL]
      exact hfac2 t
    have h1 : lattes7 w (lattes2 t) =
        t * (t - 8) ^ 3 * (quadL2Num w t) ^ 3 / (64 * (t + 1) ^ 3 * (lin7 w t) ^ 6 * (cubF3 w t) ^ 6) := by
      unfold lattes7
      rw [hlin_l2, hquad_l2]
      unfold lattes2
      field_simp [h64, h4096, ht1, hL, hF3]
      ring
    have h2 : lattes2 (lattes7 w t) =
        t * (t - 8) ^ 3 * (quadL2Num w t) ^ 3 / (64 * (t + 1) ^ 3 * (lin7 w t) ^ 6 * (cubF3 w t) ^ 6) := by
      unfold lattes2
      rw [hL7_p1]
      unfold lattes7
      have hf3 := hfac3 t
      have hcube : (quad7 w t) ^ 3 * (t * (quad7 w t) ^ 3 - 8 * (lin7 w t) ^ 6) ^ 3 =
          (t - 8) ^ 3 * (quadL2Num w t) ^ 3 := by
        calc (quad7 w t) ^ 3 * (t * (quad7 w t) ^ 3 - 8 * (lin7 w t) ^ 6) ^ 3
            = (quad7 w t * (t * (quad7 w t) ^ 3 - 8 * (lin7 w t) ^ 6)) ^ 3 := by ring
          _ = ((t - 8) * quadL2Num w t) ^ 3 := by rw [hf3]
          _ = (t - 8) ^ 3 * (quadL2Num w t) ^ 3 := by ring
      field_simp [h64, ht1, hL, hF3]
      calc _ = t * ((quad7 w t) ^ 3 * (t * (quad7 w t) ^ 3 - 8 * (lin7 w t) ^ 6) ^ 3) := by ring
        _ = t * ((t - 8) ^ 3 * (quadL2Num w t) ^ 3) := by rw [hcube]
        _ = _ := by ring
    exact ⟨h1, h2, h1.trans h2.symm⟩
  have hω2 : (-1 - ω) ^ 2 + (-1 - ω) + 1 = 0 := by
    calc (-1 - ω) ^ 2 + (-1 - ω) + 1 = ω ^ 2 + ω + 1 := by ring
      _ = 0 := hω
  exact ⟨(hcore ω hω).1, (hcore ω hω).2, fun t ht1 hL hF3 => ((hcore (-1 - ω) hω2).2 t ht1 hL hF3).2.2⟩

end B66H_2
