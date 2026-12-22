import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B67G_1

def lin5 {F : Type*} [CommRing F] (I t : F) : F :=
  (2 + I) * t + I

def quad5 {F : Type*} [CommRing F] (I t : F) : F :=
  t ^ 2 + (2 - 4 * I) * t + (-3 - 4 * I)

def q4Poly {F : Type*} [CommRing F] (I t : F) : F :=
  (t + 1) ^ 4 - 4 * (2 - 4 * I) * t * (t + 1) ^ 2 + 16 * (-3 - 4 * I) * t ^ 2

def linL1 {F : Type*} [CommRing F] (I t : F) : F :=
  -(2 + I) * (t + 1) ^ 2 + 4 * I * t

def lattes1pi {F : Type*} [Field F] (t : F) : F :=
  -((t + 1) ^ 2) / (4 * t)

def lattes2 {F : Type*} [Field F] (t : F) : F :=
  lattes1pi (lattes1pi t)

def lattes5 {F : Type*} [Field F] (I t : F) : F :=
  t * (quad5 I t) ^ 2 / (lin5 I t) ^ 4

/-- `j = 1728` `G_4`-Quotient (`t = x^2 / a`) Degree-10 & Degree-20 CM Lattès Commutation
    `L_{2+i} ∘ L_{1+i} = L_{1+i} ∘ L_{2+i}`, `L_{2+i} ∘ L_2 = L_2 ∘ L_{2+i}`, and Conjugate Dual `[2 - i]`
    over ANY `Field F` (`char ≠ 2`, `I^2 + 1 = 0`). -/
theorem j1728_deg10_deg20_lattes_commutation_and_dual {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (I : F) (hI : I ^ 2 + 1 = 0) :
    (∀ t : F,
      t * (quad5 I t) ^ 2 + (lin5 I t) ^ 4 = (t + 1) * q4Poly I t ∧
      (linL1 I t) ^ 2 = (lin5 I t) ^ 2 * quad5 I t) ∧
    (∀ t : F, t ≠ 0 → lin5 I t ≠ 0 → quad5 I t ≠ 0 →
      lattes5 I (lattes1pi t) =
        -((t + 1) ^ 2) * (q4Poly I t) ^ 2 / (4 * t * (quad5 I t) ^ 2 * (lin5 I t) ^ 4) ∧
      lattes1pi (lattes5 I t) =
        -((t + 1) ^ 2) * (q4Poly I t) ^ 2 / (4 * t * (quad5 I t) ^ 2 * (lin5 I t) ^ 4) ∧
      lattes5 I (lattes1pi t) = lattes1pi (lattes5 I t)) ∧
    (∀ t : F, t ≠ 0 → t + 1 ≠ 0 → lin5 I t ≠ 0 → quad5 I t ≠ 0 → q4Poly I t ≠ 0 →
      lattes5 I (lattes2 t) = lattes2 (lattes5 I t)) ∧
    (∀ t : F, t ≠ 0 → t + 1 ≠ 0 → lin5 (-I) t ≠ 0 → quad5 (-I) t ≠ 0 → q4Poly (-I) t ≠ 0 →
      lattes5 (-I) (lattes1pi t) = lattes1pi (lattes5 (-I) t) ∧
      lattes5 (-I) (lattes2 t) = lattes2 (lattes5 (-I) t)) := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 h2
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 4 ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 h4
  have hcore : ∀ (j : F), j ^ 2 + 1 = 0 →
      (∀ t : F,
        t * (quad5 j t) ^ 2 + (lin5 j t) ^ 4 = (t + 1) * q4Poly j t ∧
        (linL1 j t) ^ 2 = (lin5 j t) ^ 2 * quad5 j t) ∧
      (∀ t : F, t ≠ 0 → lin5 j t ≠ 0 → quad5 j t ≠ 0 →
        lattes5 j (lattes1pi t) =
          -((t + 1) ^ 2) * (q4Poly j t) ^ 2 / (4 * t * (quad5 j t) ^ 2 * (lin5 j t) ^ 4) ∧
        lattes1pi (lattes5 j t) =
          -((t + 1) ^ 2) * (q4Poly j t) ^ 2 / (4 * t * (quad5 j t) ^ 2 * (lin5 j t) ^ 4) ∧
        lattes5 j (lattes1pi t) = lattes1pi (lattes5 j t)) ∧
      (∀ t : F, t ≠ 0 → t + 1 ≠ 0 → lin5 j t ≠ 0 → quad5 j t ≠ 0 → q4Poly j t ≠ 0 →
        lattes5 j (lattes2 t) = lattes2 (lattes5 j t)) := by
    intro j hj
    have hj2 : j ^ 2 = -1 := by
      calc j ^ 2 = (j ^ 2 + 1) - 1 := by ring
        _ = -1 := by rw [hj]; ring
    have hj3 : j ^ 3 = -j := by
      calc j ^ 3 = j ^ 2 * j := by ring
        _ = -j := by rw [hj2]; ring
    have hj4 : j ^ 4 = 1 := by
      calc j ^ 4 = (j ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hj2]; ring
    have hfac1 : ∀ t : F, t * (quad5 j t) ^ 2 + (lin5 j t) ^ 4 = (t + 1) * q4Poly j t := by
      intro t; unfold quad5 lin5 q4Poly
      ring_nf; simp only [hj4, hj3, hj2]; ring
    have hfac2 : ∀ t : F, (linL1 j t) ^ 2 = (lin5 j t) ^ 2 * quad5 j t := by
      intro t; unfold linL1 lin5 quad5
      ring_nf; simp only [hj3, hj2]; ring
    have hcomm10 : ∀ t : F, t ≠ 0 → lin5 j t ≠ 0 → quad5 j t ≠ 0 →
        lattes5 j (lattes1pi t) =
          -((t + 1) ^ 2) * (q4Poly j t) ^ 2 / (4 * t * (quad5 j t) ^ 2 * (lin5 j t) ^ 4) ∧
        lattes1pi (lattes5 j t) =
          -((t + 1) ^ 2) * (q4Poly j t) ^ 2 / (4 * t * (quad5 j t) ^ 2 * (lin5 j t) ^ 4) ∧
        lattes5 j (lattes1pi t) = lattes1pi (lattes5 j t) := by
      intro t ht hL hQ
      have hlinL1_ne : linL1 j t ≠ 0 := by
        intro h0
        have hsq := hfac2 t
        rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hsq
        have hnz : (lin5 j t) ^ 2 * quad5 j t ≠ 0 := mul_ne_zero (pow_ne_zero 2 hL) hQ
        exact hnz hsq.symm
      have hlin_eval : lin5 j (lattes1pi t) = linL1 j t / (4 * t) := by
        unfold lin5 lattes1pi linL1
        field_simp [h4, ht]
      have hquad_eval : quad5 j (lattes1pi t) = q4Poly j t / (16 * t ^ 2) := by
        unfold quad5 lattes1pi q4Poly
        have hsq : (16 : F) = 4 ^ 2 := by ring
        rw [hsq]
        field_simp [h4, ht]
        ring
      have hL5_p1 : lattes5 j t + 1 = (t + 1) * q4Poly j t / (lin5 j t) ^ 4 := by
        unfold lattes5
        field_simp [hL]
        exact hfac1 t
      have h1 : lattes5 j (lattes1pi t) =
          -((t + 1) ^ 2) * (q4Poly j t) ^ 2 / (4 * t * (quad5 j t) ^ 2 * (lin5 j t) ^ 4) := by
        unfold lattes5
        rw [hlin_eval, hquad_eval]
        unfold lattes1pi
        have h4pow : (linL1 j t) ^ 4 = (lin5 j t) ^ 4 * (quad5 j t) ^ 2 := by
          calc (linL1 j t) ^ 4 = ((linL1 j t) ^ 2) ^ 2 := by ring
            _ = ((lin5 j t) ^ 2 * quad5 j t) ^ 2 := by rw [hfac2 t]
            _ = (lin5 j t) ^ 4 * (quad5 j t) ^ 2 := by ring
        field_simp [h4, h16, ht, hL, hQ, hlinL1_ne]
        rw [h4pow]; ring
      have h2 : lattes1pi (lattes5 j t) =
          -((t + 1) ^ 2) * (q4Poly j t) ^ 2 / (4 * t * (quad5 j t) ^ 2 * (lin5 j t) ^ 4) := by
        unfold lattes1pi
        rw [hL5_p1]
        unfold lattes5
        field_simp [h4, ht, hL, hQ]
      exact ⟨h1, h2, h1.trans h2.symm⟩
    have hcomm20 : ∀ t : F, t ≠ 0 → t + 1 ≠ 0 → lin5 j t ≠ 0 → quad5 j t ≠ 0 → q4Poly j t ≠ 0 →
        lattes5 j (lattes2 t) = lattes2 (lattes5 j t) := by
      intro t ht ht1 hL hQ hQ4
      have hL1_ne : lattes1pi t ≠ 0 := by
        unfold lattes1pi
        exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ht1)) (mul_ne_zero h4 ht)
      have hlinL1_ne : linL1 j t ≠ 0 := by
        intro h0
        have hsq := hfac2 t
        rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hsq
        exact (mul_ne_zero (pow_ne_zero 2 hL) hQ) hsq.symm
      have hlin_L1_ne : lin5 j (lattes1pi t) ≠ 0 := by
        have hlin_eval : lin5 j (lattes1pi t) = linL1 j t / (4 * t) := by
          unfold lin5 lattes1pi linL1; field_simp [h4, ht]
        rw [hlin_eval]
        exact div_ne_zero hlinL1_ne (mul_ne_zero h4 ht)
      have hquad_L1_ne : quad5 j (lattes1pi t) ≠ 0 := by
        have hquad_eval : quad5 j (lattes1pi t) = q4Poly j t / (16 * t ^ 2) := by
          unfold quad5 lattes1pi q4Poly
          have hsq : (16 : F) = 4 ^ 2 := by ring
          rw [hsq]; field_simp [h4, ht]; ring
        rw [hquad_eval]
        exact div_ne_zero hQ4 (mul_ne_zero h16 (pow_ne_zero 2 ht))
      unfold lattes2
      rw [(hcomm10 (lattes1pi t) hL1_ne hlin_L1_ne hquad_L1_ne).2.2]
      rw [(hcomm10 t ht hL hQ).2.2]
    exact ⟨fun t => ⟨hfac1 t, hfac2 t⟩, hcomm10, hcomm20⟩
  have hnegI : (-I) ^ 2 + 1 = 0 := by
    calc (-I) ^ 2 + 1 = I ^ 2 + 1 := by ring
      _ = 0 := hI
  exact ⟨(hcore I hI).1, (hcore I hI).2.1, (hcore I hI).2.2,
         fun t ht ht1 hL hQ hQ4 =>
           ⟨((hcore (-I) hnegI).2.1 t ht hL hQ).2.2,
            (hcore (-I) hnegI).2.2 t ht ht1 hL hQ hQ4⟩⟩

end B67G_1
