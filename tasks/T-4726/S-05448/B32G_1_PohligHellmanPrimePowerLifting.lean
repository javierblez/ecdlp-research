import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B32G_1

def baseP (p : ℤ) (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => baseP p d k + d k * p ^ k

private lemma baseP_tail (p : ℤ) (d : ℕ → ℤ) :
    ∀ (e k : ℕ), k ≤ e → ∃ tail : ℤ, baseP p d e - baseP p d k = p ^ k * tail := by
  intro e
  induction e with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; exact ⟨0, by ring⟩
  | succ m ih =>
    intro k hk
    by_cases hkm : k = m + 1
    · subst hkm; exact ⟨0, by ring⟩
    · have hle : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hk hkm)
      rcases ih k hle with ⟨t, ht⟩
      refine ⟨t + d m * p ^ (m - k), ?_⟩
      have hpow : p ^ k * p ^ (m - k) = p ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [show baseP p d (m + 1) = baseP p d m + d m * p ^ m from rfl]
      calc baseP p d m + d m * p ^ m - baseP p d k
          = (baseP p d m - baseP p d k) + d m * (p ^ k * p ^ (m - k)) := by rw [hpow]; ring
        _ = p ^ k * t + d m * (p ^ k * p ^ (m - k)) := by rw [ht]
        _ = p ^ k * (t + d m * p ^ (m - k)) := by ring

/-- Pohlig-Hellman Prime-Power `p^e` ECDLP Inductive Digit-Extraction Lifting & Full Reconstruction
    Theorem over ANY `AddCommGroup G`. -/
theorem pohlig_hellman_prime_power_lifting {G : Type*} [AddCommGroup G]
    (P Q : G) (p x q : ℤ) (d : ℕ → ℤ) (e : ℕ)
    (hord : (p ^ e) • P = 0)
    (hQ : Q = x • P)
    (hx : x = baseP p d e + q * p ^ e) :
    (∀ k : ℕ, k < e →
      ∃ tail' : ℤ, baseP p d e - baseP p d k = d k * p ^ k + p ^ (k + 1) * tail') ∧
    (∀ k : ℕ, k < e →
      (p ^ (e - 1 - k)) • (Q - baseP p d k • P) = d k • ((p ^ (e - 1)) • P)) ∧
    (baseP p d e • P = Q) := by
  have hstep : ∀ k : ℕ, k < e →
      ∃ tail' : ℤ, baseP p d e - baseP p d k = d k * p ^ k + p ^ (k + 1) * tail' := by
    intro k hk
    rcases baseP_tail p d e (k + 1) hk with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc baseP p d e - baseP p d k
        = (baseP p d e - baseP p d (k + 1)) + (baseP p d (k + 1) - baseP p d k) := by ring
      _ = p ^ (k + 1) * t + (baseP p d k + d k * p ^ k - baseP p d k) := by rw [ht]; rfl
      _ = d k * p ^ k + p ^ (k + 1) * t := by ring
  have hrec : baseP p d e • P = Q := by
    rw [hQ, hx, add_zsmul, mul_zsmul, hord, zsmul_zero, add_zero]
  refine ⟨hstep, ?_, hrec⟩
  intro k hk
  rcases hstep k hk with ⟨t, ht⟩
  have h1 : (e - 1 - k) + k = e - 1 := by omega
  have h2 : (e - 1 - k) + (k + 1) = e := by omega
  have hpow1 : p ^ (e - 1 - k) * p ^ k = p ^ (e - 1) := by rw [← pow_add, h1]
  have hpow2 : p ^ (e - 1 - k) * p ^ (k + 1) = p ^ e := by rw [← pow_add, h2]
  have hdiff : Q - baseP p d k • P = (d k * p ^ k + p ^ (k + 1) * t) • P := by
    calc Q - baseP p d k • P = baseP p d e • P - baseP p d k • P := by rw [hrec]
      _ = (baseP p d e - baseP p d k) • P := by rw [sub_zsmul]; abel
      _ = (d k * p ^ k + p ^ (k + 1) * t) • P := by rw [ht]
  rw [hdiff, ← mul_zsmul]
  have hexp : p ^ (e - 1 - k) * (d k * p ^ k + p ^ (k + 1) * t) =
      d k * p ^ (e - 1) + t * p ^ e := by
    calc p ^ (e - 1 - k) * (d k * p ^ k + p ^ (k + 1) * t)
        = d k * (p ^ (e - 1 - k) * p ^ k) + t * (p ^ (e - 1 - k) * p ^ (k + 1)) := by ring
      _ = d k * p ^ (e - 1) + t * p ^ e := by rw [hpow1, hpow2]
  rw [hexp, add_zsmul, mul_zsmul, mul_zsmul, hord, zsmul_zero, add_zero]

end B32G_1
