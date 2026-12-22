import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B70G_2

def lin5 {F : Type*} [CommRing F] (I t : F) : F :=
  (2 + I) * t + I

def quad5 {F : Type*} [CommRing F] (I t : F) : F :=
  t ^ 2 + (2 - 4 * I) * t + (-3 - 4 * I)

def denComp {F : Type*} [CommRing F] (I t : F) : F :=
  (2 - I) * t * (quad5 I t) ^ 2 - I * (lin5 I t) ^ 4

def quadComp {F : Type*} [CommRing F] (I t : F) : F :=
  t ^ 2 * (quad5 I t) ^ 4 + (2 + 4 * I) * t * (quad5 I t) ^ 2 * (lin5 I t) ^ 4 +
    (-3 + 4 * I) * (lin5 I t) ^ 8

def psi5Poly {F : Type*} [CommRing F] (t : F) : F :=
  5 * t ^ 6 + 62 * t ^ 5 - 105 * t ^ 4 - 300 * t ^ 3 - 125 * t ^ 2 - 50 * t + 1

def num5Poly {F : Type*} [CommRing F] (t : F) : F :=
  t ^ 12 - 100 * t ^ 11 + 2250 * t ^ 10 + 11900 * t ^ 9 + 45415 * t ^ 8 +
    85624 * t ^ 7 + 110060 * t ^ 6 + 47000 * t ^ 5 - 27425 * t ^ 4 -
    16020 * t ^ 3 + 2794 * t ^ 2 + 620 * t + 25

def lattes5 {F : Type*} [Field F] (I t : F) : F :=
  t * (quad5 I t) ^ 2 / (lin5 I t) ^ 4

def lattesQuint {F : Type*} [Field F] (t : F) : F :=
  t * (num5Poly t) ^ 2 / (psi5Poly t) ^ 4

/-- `j = 1728` `G_4`-Quotient Degree-25 Conjugate-Product Lattès Identity
    `L_{2-i} ∘ L_{2+i} = L_{2+i} ∘ L_{2-i} = L_5` with Complete Imaginary-Unit Cancellation into `ψ_5(t)`. -/
theorem j1728_deg25_lattes_conjugate_product_l5 {F : Type*} [Field F]
    (I : F) (hI : I ^ 2 + 1 = 0) :
    (∀ t : F,
      lin5 I t * denComp I t = psi5Poly t ∧
      lin5 (-I) t * denComp (-I) t = psi5Poly t ∧
      quad5 I t * quadComp I t = num5Poly t ∧
      quad5 (-I) t * quadComp (-I) t = num5Poly t) ∧
    (∀ t : F, lin5 I t ≠ 0 → lin5 (-I) t ≠ 0 → psi5Poly t ≠ 0 →
      lattes5 (-I) (lattes5 I t) = lattesQuint t ∧
      lattes5 I (lattes5 (-I) t) = lattesQuint t ∧
      lattes5 (-I) (lattes5 I t) = lattes5 I (lattes5 (-I) t)) := by
  have hcore : ∀ (j : F), j ^ 2 + 1 = 0 →
      (∀ t : F, lin5 j t * denComp j t = psi5Poly t ∧ quad5 j t * quadComp j t = num5Poly t) ∧
      (∀ t : F, lin5 j t ≠ 0 → psi5Poly t ≠ 0 → lattes5 (-j) (lattes5 j t) = lattesQuint t) := by
    intro j hj
    have hj2 : j ^ 2 = -1 := by
      calc j ^ 2 = (j ^ 2 + 1) - 1 := by ring
        _ = -1 := by rw [hj]; ring
    have hj3 : j ^ 3 = -j := by calc j ^ 3 = j ^ 2 * j := by ring
      _ = -j := by rw [hj2]; ring
    have hj4 : j ^ 4 = 1 := by calc j ^ 4 = (j ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hj2]; ring
    have hj5 : j ^ 5 = j := by calc j ^ 5 = j ^ 4 * j := by ring
      _ = j := by rw [hj4, one_mul]
    have hj6 : j ^ 6 = -1 := by calc j ^ 6 = j ^ 4 * j ^ 2 := by ring
      _ = -1 := by rw [hj4, one_mul, hj2]
    have hj7 : j ^ 7 = -j := by calc j ^ 7 = j ^ 4 * j ^ 3 := by ring
      _ = -j := by rw [hj4, one_mul, hj3]
    have hj8 : j ^ 8 = 1 := by calc j ^ 8 = (j ^ 4) ^ 2 := by ring
      _ = 1 := by rw [hj4, one_pow]
    have hj9 : j ^ 9 = j := by calc j ^ 9 = j ^ 8 * j := by ring
      _ = j := by rw [hj8, one_mul]
    have hj10 : j ^ 10 = -1 := by calc j ^ 10 = j ^ 8 * j ^ 2 := by ring
      _ = -1 := by rw [hj8, one_mul, hj2]
    have hden_id : ∀ t : F, lin5 j t * denComp j t = psi5Poly t := by
      intro t; simp only [denComp, lin5, quad5, psi5Poly]
      ring_nf; simp only [hj6, hj5, hj4, hj3, hj2]; ring
    have hnum_id : ∀ t : F, quad5 j t * quadComp j t = num5Poly t := by
      intro t; simp only [quadComp, quad5, lin5, num5Poly]
      ring_nf; simp only [hj10, hj9, hj8, hj7, hj6, hj5, hj4, hj3, hj2]; ring
    refine ⟨fun t => ⟨hden_id t, hnum_id t⟩, ?_⟩
    intro t hL hD5
    have hden_ne : denComp j t ≠ 0 := by
      intro h0
      have h := hden_id t
      rw [h0, mul_zero] at h
      exact hD5 h.symm
    have hlin_eval : lin5 (-j) (lattes5 j t) = denComp j t / (lin5 j t) ^ 4 := by
      change (2 + -j) * (t * (quad5 j t) ^ 2 / (lin5 j t) ^ 4) + (-j) =
        ((2 - j) * t * (quad5 j t) ^ 2 - j * (lin5 j t) ^ 4) / (lin5 j t) ^ 4
      field_simp [hL]
      ring
    have hquad_eval : quad5 (-j) (lattes5 j t) = quadComp j t / (lin5 j t) ^ 8 := by
      change (t * (quad5 j t) ^ 2 / (lin5 j t) ^ 4) ^ 2 +
          (2 - 4 * -j) * (t * (quad5 j t) ^ 2 / (lin5 j t) ^ 4) + (-3 - 4 * -j) =
        (t ^ 2 * (quad5 j t) ^ 4 + (2 + 4 * j) * t * (quad5 j t) ^ 2 * (lin5 j t) ^ 4 +
          (-3 + 4 * j) * (lin5 j t) ^ 8) / (lin5 j t) ^ 8
      field_simp [hL]
      ring
    change lattes5 j t * (quad5 (-j) (lattes5 j t)) ^ 2 / (lin5 (-j) (lattes5 j t)) ^ 4 =
      t * (num5Poly t) ^ 2 / (psi5Poly t) ^ 4
    rw [hlin_eval, hquad_eval]
    unfold lattes5
    have hd4 : (lin5 j t) ^ 4 * (denComp j t) ^ 4 = (psi5Poly t) ^ 4 := by
      calc (lin5 j t) ^ 4 * (denComp j t) ^ 4 = (lin5 j t * denComp j t) ^ 4 := by ring
        _ = (psi5Poly t) ^ 4 := by rw [hden_id t]
    have hn2 : (quad5 j t) ^ 2 * (quadComp j t) ^ 2 = (num5Poly t) ^ 2 := by
      calc (quad5 j t) ^ 2 * (quadComp j t) ^ 2 = (quad5 j t * quadComp j t) ^ 2 := by ring
        _ = (num5Poly t) ^ 2 := by rw [hnum_id t]
    field_simp [hL, hden_ne, hD5]
    calc t * (quad5 j t) ^ 2 * (quadComp j t) ^ 2 * (psi5Poly t) ^ 4
        = t * ((quad5 j t) ^ 2 * (quadComp j t) ^ 2) * (psi5Poly t) ^ 4 := by ring
      _ = t * (num5Poly t) ^ 2 * ((lin5 j t) ^ 4 * (denComp j t) ^ 4) := by rw [hn2, ← hd4]
      _ = _ := by ring
  have hnegI : (-I) ^ 2 + 1 = 0 := by
    calc (-I) ^ 2 + 1 = I ^ 2 + 1 := by ring
      _ = 0 := hI
  have cP := hcore I hI
  have cM := hcore (-I) hnegI
  refine ⟨fun t => ⟨(cP.1 t).1, (cM.1 t).1, (cP.1 t).2, (cM.1 t).2⟩, ?_⟩
  intro t hLP hLM hD5
  have h1 : lattes5 (-I) (lattes5 I t) = lattesQuint t := cP.2 t hLP hD5
  have h2 : lattes5 I (lattes5 (-I) t) = lattesQuint t := by
    have := cM.2 t hLM hD5; simpa only [neg_neg] using this
  exact ⟨h1, h2, h1.trans h2.symm⟩

end B70G_2
