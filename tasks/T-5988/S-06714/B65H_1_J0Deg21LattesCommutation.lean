import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B65H_1

def lin7 {F : Type*} [CommRing F] (ω t : F) : F :=
  (2 - ω) * t - 4 * (1 + ω)

def quad7 {F : Type*} [CommRing F] (ω t : F) : F :=
  t ^ 2 + (44 + 48 * ω) * t + (16 + 48 * ω)

def polyP6 {F : Type*} [CommRing F] (ω t : F) : F :=
  (t + 4) ^ 6 - 27 * (44 + 48 * ω) * t ^ 2 * (t + 4) ^ 3 + 729 * (16 + 48 * ω) * t ^ 4

def lattes7 {F : Type*} [Field F] (ω t : F) : F :=
  t * (quad7 ω t) ^ 3 / (lin7 ω t) ^ 6

def lattesS3 {F : Type*} [Field F] (t : F) : F :=
  -(t + 4) ^ 3 / (27 * t ^ 2)

/-- `j = 0` `G_3`-Quotient (`t = x^3 / b`) Degree-21 Lattès Commutation `L_{2-ω} ∘ L_{√-3} = L_{√-3} ∘ L_{2-ω}`
    and Conjugate Dual `[3 + ω]` over ANY `Field F` (`char ≠ 3`, `ω^2 + ω + 1 = 0`). -/
theorem j0_deg21_lattes_commutation_and_dual {F : Type*} [Field F]
    (h3 : (3 : F) ≠ 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    (∀ t : F,
      (2 - ω) * (t + 4) ^ 3 + 108 * (1 + ω) * t ^ 2 = lin7 ω t * quad7 ω t ∧
      t * (quad7 ω t) ^ 3 + 4 * (lin7 ω t) ^ 6 = (t + 4) * polyP6 ω t) ∧
    (∀ t : F, t ≠ 0 → lin7 ω t ≠ 0 → quad7 ω t ≠ 0 →
      lattes7 ω (lattesS3 t) = -(t + 4) ^ 3 * (polyP6 ω t) ^ 3 / (27 * t ^ 2 * (lin7 ω t) ^ 6 * (quad7 ω t) ^ 6) ∧
      lattesS3 (lattes7 ω t) = -(t + 4) ^ 3 * (polyP6 ω t) ^ 3 / (27 * t ^ 2 * (lin7 ω t) ^ 6 * (quad7 ω t) ^ 6) ∧
      lattes7 ω (lattesS3 t) = lattesS3 (lattes7 ω t)) ∧
    (∀ t : F, t ≠ 0 → lin7 (-1 - ω) t ≠ 0 → quad7 (-1 - ω) t ≠ 0 →
      lattes7 (-1 - ω) (lattesS3 t) = lattesS3 (lattes7 (-1 - ω) t)) := by
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by ring
    rw [this]; exact pow_ne_zero 3 h3
  have hcore : ∀ (w : F), w ^ 2 + w + 1 = 0 →
      (∀ t : F,
        (2 - w) * (t + 4) ^ 3 + 108 * (1 + w) * t ^ 2 = lin7 w t * quad7 w t ∧
        t * (quad7 w t) ^ 3 + 4 * (lin7 w t) ^ 6 = (t + 4) * polyP6 w t) ∧
      (∀ t : F, t ≠ 0 → lin7 w t ≠ 0 → quad7 w t ≠ 0 →
        lattes7 w (lattesS3 t) = -(t + 4) ^ 3 * (polyP6 w t) ^ 3 / (27 * t ^ 2 * (lin7 w t) ^ 6 * (quad7 w t) ^ 6) ∧
        lattesS3 (lattes7 w t) = -(t + 4) ^ 3 * (polyP6 w t) ^ 3 / (27 * t ^ 2 * (lin7 w t) ^ 6 * (quad7 w t) ^ 6) ∧
        lattes7 w (lattesS3 t) = lattesS3 (lattes7 w t)) := by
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
    have hfac1 : ∀ t : F, (2 - w) * (t + 4) ^ 3 + 108 * (1 + w) * t ^ 2 = lin7 w t * quad7 w t := by
      intro t; unfold lin7 quad7
      ring_nf; simp only [hw2]; ring
    have hfac2 : ∀ t : F, t * (quad7 w t) ^ 3 + 4 * (lin7 w t) ^ 6 = (t + 4) * polyP6 w t := by
      intro t; unfold lin7 quad7 polyP6
      ring_nf; simp only [hw6, hw5, hw4, hw3, hw2]; ring
    refine ⟨fun t => ⟨hfac1 t, hfac2 t⟩, ?_⟩
    intro t ht hL hQ
    have hlin_s3 : lin7 w (lattesS3 t) = -(lin7 w t * quad7 w t) / (27 * t ^ 2) := by
      unfold lin7 lattesS3
      field_simp [h27, ht]
      have hf := hfac1 t
      unfold lin7 quad7 at hf
      calc _ = -((2 - w) * (t + 4) ^ 3 + 108 * (1 + w) * t ^ 2) := by ring
        _ = -(((2 - w) * t - 4 * (1 + w)) * (t ^ 2 + (44 + 48 * w) * t + (16 + 48 * w))) := by rw [hf]
    have hquad_s3 : quad7 w (lattesS3 t) = polyP6 w t / (729 * t ^ 4) := by
      unfold quad7 lattesS3 polyP6
      have h729 : (729 : F) = 27 ^ 2 := by ring
      rw [h729]
      field_simp [h27, ht]
      ring
    have hL7_p4 : lattes7 w t + 4 = (t + 4) * polyP6 w t / (lin7 w t) ^ 6 := by
      unfold lattes7
      field_simp [hL]
      rw [← hfac2 t]; ring
    have h1 : lattes7 w (lattesS3 t) =
        -(t + 4) ^ 3 * (polyP6 w t) ^ 3 / (27 * t ^ 2 * (lin7 w t) ^ 6 * (quad7 w t) ^ 6) := by
      unfold lattes7
      rw [hlin_s3, hquad_s3]
      unfold lattesS3
      have h729 : (729 : F) ≠ 0 := by rw [show (729 : F) = 27 ^ 2 by ring]; exact pow_ne_zero 2 h27
      field_simp [h27, h729, ht, hL, hQ]
      ring
    have h2 : lattesS3 (lattes7 w t) =
        -(t + 4) ^ 3 * (polyP6 w t) ^ 3 / (27 * t ^ 2 * (lin7 w t) ^ 6 * (quad7 w t) ^ 6) := by
      unfold lattesS3
      rw [hL7_p4]
      unfold lattes7
      field_simp [h27, ht, hL, hQ]
    exact ⟨h1, h2, h1.trans h2.symm⟩
  have hω2 : (-1 - ω) ^ 2 + (-1 - ω) + 1 = 0 := by
    calc (-1 - ω) ^ 2 + (-1 - ω) + 1 = ω ^ 2 + ω + 1 := by ring
      _ = 0 := hω
  exact ⟨(hcore ω hω).1, (hcore ω hω).2, fun t ht hL hQ => ((hcore (-1 - ω) hω2).2 t ht hL hQ).2.2⟩

end B65H_1
