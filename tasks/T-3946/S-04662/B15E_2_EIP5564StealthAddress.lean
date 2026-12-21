import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B15E_2

/-- Ethereum EIP-5564 / CryptoNote dual-key stealth address correctness over ANY `AddCommGroup G`:
    (1) sender's shared secret `r•V` equals view-scanner's `v•R`,
    (2) view-only scanner recognizes the stealth address `S + H(v•R)•P` without knowing spend key `s`,
    and (3) recipient's derived private spend key `s + H(v•R)` controls the exact stealth address. -/
theorem eip5564_dual_key_stealth_address {G : Type*} [AddCommGroup G]
    (P S V R : G) (H : G → ℤ) (s v r : ℤ)
    (hS : S = s • P) (hV : V = v • P) (hR : R = r • P) :
    r • V = v • R ∧
    S + H (r • V) • P = S + H (v • R) • P ∧
    (s + H (v • R)) • P = S + H (r • V) • P := by
  have hecdh : r • V = v • R := by
    rw [hV, hR, ← mul_zsmul, ← mul_zsmul, Int.mul_comm]
  refine ⟨hecdh, by rw [hecdh], ?_⟩
  rw [hecdh, add_zsmul, hS]

end B15E_2
