import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B12B_1

/-- Universal elliptic-curve 2-cycle conservation theorem: any 2-cycle `#E_1(F_p) = q`, `#E_2(F_q) = p`
    necessarily satisfies `t1 + t2 = 2` and identical CM discriminants `4*p - t1^2 = 4*q - t2^2`. -/
theorem two_cycle_trace_and_disc_invariant (p q t1 t2 : ℤ)
    (h1 : p + 1 - t1 = q) (h2 : q + 1 - t2 = p) :
    t1 + t2 = 2 ∧ 4 * p - t1 ^ 2 = 4 * q - t2 ^ 2 := by
  have ht : t1 + t2 = 2 := by linarith
  have hq : q = p + 1 - t1 := h1.symm
  have ht2 : t2 = 2 - t1 := by linarith
  refine ⟨ht, ?_⟩
  rw [hq, ht2]
  ring

/-- Concrete Halo 2 / Zcash Orchard `Pasta` (`j = 0`, `y^2 = x^3 + 5`) 2-cycle primes. -/
def pPallas : ℤ := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
def pVesta : ℤ := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
def tPallas : ℤ := -0x47afc1f319ba33ffffffff
def tVesta : ℤ := 0x47afc1f319ba3400000001

/-- Machine-checked Halo 2 `Pallas`/`Vesta` 2-cycle certificate: exact opposite-order cycle,
    `tPallas + tVesta = 2`, 32-bit FFT 2-adicity `2^32 ∣ (p - 1)`, and `p ≡ 1 (mod 3)`. -/
theorem pasta_2cycle_concrete_cert :
    pPallas + 1 - tPallas = pVesta ∧
    pVesta + 1 - tVesta = pPallas ∧
    tPallas + tVesta = 2 ∧
    (pPallas - 1) % (2 ^ 32) = 0 ∧
    (pVesta - 1) % (2 ^ 32) = 0 ∧
    pPallas % 3 = 1 ∧
    pVesta % 3 = 1 := by
  unfold pPallas pVesta tPallas tVesta
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B12B_1
