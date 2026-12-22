import Mathlib

namespace ECDLP
namespace R323

/-- `ECDLP.R323.H1`: exact integer Picard-Fuchs coefficient identity. -/
theorem H1 (p m k b0 b1 : ℤ) (hp : 2 * m + 1 = p)
    (hb : (k + 1) * b1 = (m - k) * b0) :
    4 * (k + 1) ^ 2 * b1 ^ 2 - (2 * k + 1) ^ 2 * b0 ^ 2 =
      p * (p - 4 * k - 2) * b0 ^ 2 := by
  have hsquare : (k + 1) ^ 2 * b1 ^ 2 = (m - k) ^ 2 * b0 ^ 2 := by
    calc
      (k + 1) ^ 2 * b1 ^ 2 = ((k + 1) * b1) ^ 2 := by ring
      _ = ((m - k) * b0) ^ 2 := by rw [hb]
      _ = (m - k) ^ 2 * b0 ^ 2 := by ring
  rw [← hp]
  have h4 : 4 * (k + 1) ^ 2 * b1 ^ 2 = 4 * (m - k) ^ 2 * b0 ^ 2 := by
    calc
      4 * (k + 1) ^ 2 * b1 ^ 2 = 4 * ((k + 1) ^ 2 * b1 ^ 2) := by ring
      _ = 4 * ((m - k) ^ 2 * b0 ^ 2) := by rw [hsquare]
      _ = 4 * (m - k) ^ 2 * b0 ^ 2 := by ring
  rw [h4]
  ring

/-- `ECDLP.R323.H2`: differentiated Picard-Fuchs zero-derivative propagation. -/
theorem H2 (K : Type) [Field K] (lam d0 d1 d2 : K) (j : ℕ)
    (hns : 4 * lam * (1 - lam) ≠ 0)
    (hrec : 4 * lam * (1 - lam) * d2 +
      4 * ((j : K) + 1) * (1 - 2 * lam) * d1 -
      (2 * (j : K) + 1) ^ 2 * d0 = 0)
    (h0 : d0 = 0) (h1 : d1 = 0) : d2 = 0 := by
  rw [h0, h1] at hrec
  simp only [mul_zero, sub_zero, add_zero] at hrec
  exact (mul_eq_zero.mp hrec).resolve_left hns

/-- The differentiated Picard-Fuchs recurrence for the derivative sequence. -/
def PFRec (K : Type) [Field K] (lam : K) (d : ℕ → K) : Prop :=
  ∀ j : ℕ,
    4 * lam * (1 - lam) * d (j + 2) +
      4 * ((j : K) + 1) * (1 - 2 * lam) * d (j + 1) -
      (2 * (j : K) + 1) ^ 2 * d j = 0

/-- `ECDLP.R323.H3`: if the differentiated Picard-Fuchs recurrence holds at a
non-singular point `4*lam*(1-lam) != 0` and `d 0 = d 1 = 0`, then every term
`d j` vanishes. -/
theorem H3 (K : Type) [Field K] (lam : K) (hns : 4 * lam * (1 - lam) ≠ 0)
    (d : ℕ → K) (hrec : PFRec K lam d) (h0 : d 0 = 0) (h1 : d 1 = 0) :
    ∀ j : ℕ, d j = 0 := by
  have hpair : ∀ j : ℕ, d j = 0 ∧ d (j + 1) = 0 := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
        obtain ⟨hj, hj1⟩ := ih
        have hstep := hrec j
        rw [hj, hj1] at hstep
        simp only [mul_zero, sub_zero, add_zero] at hstep
        have hdj2 : d (j + 2) = 0 :=
          (mul_eq_zero.mp hstep).resolve_left hns
        exact ⟨hj1, hdj2⟩
  exact fun j => (hpair j).1

/-- If `d m != 0`, the recurrence at a non-singular point rules out the
simultaneous vanishing `d 0 = 0, d 1 = 0` (no repeated root). -/
theorem H3_no_repeated_root (K : Type) [Field K] (lam : K)
    (hns : 4 * lam * (1 - lam) ≠ 0) (d : ℕ → K) (hrec : PFRec K lam d)
    (m : ℕ) (hm : d m ≠ 0) : ¬ (d 0 = 0 ∧ d 1 = 0) := by
  rintro ⟨h0, h1⟩
  exact hm (H3 K lam hns d hrec h0 h1 m)

/-- `ECDLP.R323.main`: assembly of H1, H2, and H3. -/
theorem main :
    (∀ p m k b0 b1 : ℤ, 2 * m + 1 = p →
      (k + 1) * b1 = (m - k) * b0 →
      4 * (k + 1) ^ 2 * b1 ^ 2 - (2 * k + 1) ^ 2 * b0 ^ 2 =
        p * (p - 4 * k - 2) * b0 ^ 2) ∧
    (∀ (K : Type) [Field K] (lam d0 d1 d2 : K) (j : ℕ),
      4 * lam * (1 - lam) ≠ 0 →
      4 * lam * (1 - lam) * d2 +
        4 * ((j : K) + 1) * (1 - 2 * lam) * d1 -
        (2 * (j : K) + 1) ^ 2 * d0 = 0 →
      d0 = 0 → d1 = 0 → d2 = 0) ∧
    (∀ (K : Type) [Field K] (lam : K), 4 * lam * (1 - lam) ≠ 0 →
      ∀ (d : ℕ → K), PFRec K lam d → d 0 = 0 → d 1 = 0 →
        ∀ j : ℕ, d j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p m k b0 b1 hp hb
    exact H1 p m k b0 b1 hp hb
  · intro K _ lam d0 d1 d2 j hns hrec h0 h1
    exact H2 K lam d0 d1 d2 j hns hrec h0 h1
  · intro K _ lam hns d hrec h0 h1
    exact H3 K lam hns d hrec h0 h1

end R323
end ECDLP
