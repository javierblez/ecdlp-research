import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B39E_1

/-- RFC 9382 `SPAKE2` Password-Authenticated Key Exchange: Shared-Key Agreement, Cofactor-`h`
    Small-Subgroup Immunity & Exact Password-Mismatch Divergence Theorem over ANY `AddCommGroup G`. -/
theorem rfc9382_spake2_pake_agreement_and_security {G : Type*} [AddCommGroup G]
    (G0 M N : G) (h x y wA wB : ℤ) :
    let pA := x • G0 + wA • M
    let pB := y • G0 + wB • N
    let KA := (h * x) • (pB - wA • N)
    let KB := (h * y) • (pA - wB • M)
    (wA = wB → KA = (h * x * y) • G0 ∧ KB = (h * x * y) • G0 ∧ KA = KB) ∧
    (∀ Q : G, h • Q = 0 →
      (h * x) • (pB + Q - wA • N) = KA ∧ (h * y) • (pA + Q - wB • M) = KB) ∧
    KA - KB = (h * (wB - wA)) • (x • N + y • M) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h1 : y • G0 + wA • N - wA • N = y • G0 := by abel
    have h2 : x • G0 + wA • M - wA • M = x • G0 := by abel
    rw [h1, h2, ← mul_zsmul, ← mul_zsmul]
    have hc : h * y * x = h * x * y := by ring
    rw [hc]
    exact ⟨rfl, rfl, rfl⟩
  · intro Q hQ
    have hkill : ∀ k : ℤ, (h * k) • Q = 0 := fun k => by
      rw [mul_comm, mul_zsmul, hQ, zsmul_zero]
    constructor
    · have hs : y • G0 + wB • N + Q - wA • N = (y • G0 + wB • N - wA • N) + Q := by abel
      rw [hs, zsmul_add, hkill x, add_zero]
    · have hs : x • G0 + wA • M + Q - wB • M = (x • G0 + wA • M - wB • M) + Q := by abel
      rw [hs, zsmul_add, hkill y, add_zero]
  · have hA : (h * x) • (y • G0 + wB • N - wA • N) =
        (h * x * y) • G0 + (h * x * (wB - wA)) • N := by
      have hs : y • G0 + wB • N - wA • N = y • G0 + (wB - wA) • N := by rw [sub_zsmul]; abel
      rw [hs, zsmul_add, ← mul_zsmul, ← mul_zsmul]
    have hB : (h * y) • (x • G0 + wA • M - wB • M) =
        (h * x * y) • G0 - (h * y * (wB - wA)) • M := by
      have hs : x • G0 + wA • M - wB • M = x • G0 - (wB - wA) • M := by rw [sub_zsmul]; abel
      rw [hs, zsmul_sub, ← mul_zsmul, ← mul_zsmul, show h * y * x = h * x * y by ring]
    rw [hA, hB, zsmul_add, ← mul_zsmul, ← mul_zsmul,
        show h * (wB - wA) * x = h * x * (wB - wA) by ring,
        show h * (wB - wA) * y = h * y * (wB - wA) by ring]
    abel

end B39E_1
