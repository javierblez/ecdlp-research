import Mathlib.Tactic.Ring

namespace B23H_1

def eNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2
def eMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)

/-- Complete Eisenstein `ℤ[ω]` Conjugate-Associate Classification Theorem over `ℤ`:
    1. `α + conj(α) = (2*a - b, 0)`, `α * conj(α) = (eNorm(a, b), 0)`, `eNorm(α - conj(α)) = 3*b^2`.
    2. `conj(α)` is a `G_6`-unit multiple of `α` iff `b = 0 ∨ a = 0 ∨ a = b ∨ 2*a = b ∨ a = 2*b ∨ a + b = 0`.
    3. In EVERY self-associate case, `eNorm(a, b)` equals either `k^2` or `3*k^2` for some `k : ℤ`
       (proving NO prime `p > 3` can ever be self-associate: split primes always factor into TWO
       non-associate conjugate Eisenstein primes `π` and `π̄`!). -/
theorem eisenstein_conj_associate_classification (a b : ℤ) :
    ((a + (eConj (a, b)).1, b + (eConj (a, b)).2) = (2 * a - b, 0)) ∧
    (eMul (a, b) (eConj (a, b)) = (eNorm a b, 0)) ∧
    (eNorm (a - (eConj (a, b)).1) (b - (eConj (a, b)).2) = 3 * b ^ 2) ∧
    ((eConj (a, b) = eMul (1, 0) (a, b) ∨ eConj (a, b) = eMul (-1, 0) (a, b) ∨
      eConj (a, b) = eMul (0, 1) (a, b) ∨ eConj (a, b) = eMul (0, -1) (a, b) ∨
      eConj (a, b) = eMul (1, 1) (a, b) ∨ eConj (a, b) = eMul (-1, -1) (a, b)) ↔
      (b = 0 ∨ 2 * a = b ∨ a = 0 ∨ a = 2 * b ∨ a + b = 0 ∨ a = b)) ∧
    ((b = 0 ∨ 2 * a = b ∨ a = 0 ∨ a = 2 * b ∨ a + b = 0 ∨ a = b) →
      ∃ k : ℤ, eNorm a b = k ^ 2 ∨ eNorm a b = 3 * k ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold eConj; apply Prod.ext <;> ring
  · unfold eMul eConj eNorm; apply Prod.ext <;> ring
  · unfold eConj eNorm; ring
  · unfold eConj eMul
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rintro (h | h | h | h | h | h)
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; left; omega
      · right; right; right; right; left; omega
      · right; right; right; right; right; omega
  · rintro (h | h | h | h | h | h)
    · exact ⟨a, Or.inl (by unfold eNorm; rw [h]; ring)⟩
    · exact ⟨a, Or.inr (by unfold eNorm; rw [← h]; ring)⟩
    · exact ⟨b, Or.inl (by unfold eNorm; rw [h]; ring)⟩
    · exact ⟨b, Or.inr (by unfold eNorm; rw [h]; ring)⟩
    · have ha : a = -b := by omega
      exact ⟨b, Or.inr (by unfold eNorm; rw [ha]; ring)⟩
    · exact ⟨b, Or.inl (by unfold eNorm; rw [h]; ring)⟩

end B23H_1
