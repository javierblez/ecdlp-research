import Mathlib

/-!
# `ECDLP.R323.H1` — integer coefficient identity behind the Legendre Picard-Fuchs recurrence

Let `p = 2m + 1` (odd prime in the application) and let `b0, b1` satisfy the
coefficient recurrence `(k + 1) b1 = (m - k) b0` (for the Deuring-Hasse
coefficients `b0 = binom(m,k)^2`, `b1 = binom(m,k+1)^2` this is the exact
integer form of `4(k+1)^2 c_{k+1} ≡ (2k+1)^2 c_k (mod p)`).  Then

  `4 (k+1)^2 b1^2 - (2k+1)^2 b0^2 = p (p - 4k - 2) b0^2`,

in particular `p ∣ 4 (k+1)^2 b1^2 - (2k+1)^2 b0^2`.
-/

namespace ECDLP
namespace R323

theorem H1 (p m k b0 b1 : ℤ) (hp : 2 * m + 1 = p)
    (hk : (k + 1) * b1 = (m - k) * b0) :
    4 * (k + 1) ^ 2 * b1 ^ 2 - (2 * k + 1) ^ 2 * b0 ^ 2 = p * (p - 4 * k - 2) * b0 ^ 2 := by
  have hsq : (k + 1) ^ 2 * b1 ^ 2 = (m - k) ^ 2 * b0 ^ 2 := by
    calc
      (k + 1) ^ 2 * b1 ^ 2 = ((k + 1) * b1) ^ 2 := by ring
      _ = ((m - k) * b0) ^ 2 := by rw [hk]
      _ = (m - k) ^ 2 * b0 ^ 2 := by ring
  have hcoef : 4 * (m - k) ^ 2 - (2 * k + 1) ^ 2 = p * (p - 4 * k - 2) := by
    rw [← hp]
    ring
  calc
    4 * (k + 1) ^ 2 * b1 ^ 2 - (2 * k + 1) ^ 2 * b0 ^ 2
        = (4 * (m - k) ^ 2 - (2 * k + 1) ^ 2) * b0 ^ 2 := by
          have h4 : 4 * (k + 1) ^ 2 * b1 ^ 2 = 4 * ((m - k) ^ 2 * b0 ^ 2) := by
            calc
              4 * (k + 1) ^ 2 * b1 ^ 2 = 4 * ((k + 1) ^ 2 * b1 ^ 2) := by ring
              _ = 4 * ((m - k) ^ 2 * b0 ^ 2) := by rw [hsq]
          rw [h4]; ring
    _ = p * (p - 4 * k - 2) * b0 ^ 2 := by rw [hcoef]

/-- Divisibility form: `p` divides the Picard-Fuchs coefficient defect. -/
theorem H1_dvd (p m k b0 b1 : ℤ) (hp : 2 * m + 1 = p)
    (hk : (k + 1) * b1 = (m - k) * b0) :
    p ∣ 4 * (k + 1) ^ 2 * b1 ^ 2 - (2 * k + 1) ^ 2 * b0 ^ 2 :=
  ⟨(p - 4 * k - 2) * b0 ^ 2, by rw [H1 p m k b0 b1 hp hk]; ring⟩

/-- Specialization to the canonical witness `b0 = k + 1`, `b1 = m - k`:
`4 (m-k)^2 - (2k+1)^2 = p (p - 4k - 2)`. -/
theorem H1_canonical (p m k : ℤ) (hp : 2 * m + 1 = p) :
    4 * (k + 1) ^ 2 * (m - k) ^ 2 - (2 * k + 1) ^ 2 * (k + 1) ^ 2 = p * (p - 4 * k - 2) * (k + 1) ^ 2 :=
  H1 p m k (k + 1) (m - k) hp (by ring)

end R323
end ECDLP
