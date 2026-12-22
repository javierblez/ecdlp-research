import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B40G_1

def iterF {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => f (iterF f n x)

/-- van Oorschot-Wiener (1999) Parallel Distinguished-Points Pollard-Rho Deterministic Tail-Merging
    & Exact Central-Server Discrete-Log Extraction Theorem over ANY `AddCommGroup G`. -/
theorem parallel_distinguished_points_rho_and_extraction {G : Type*} [AddCommGroup G]
    (f : G → G) (isDP : G → Prop) (G0 : G) (r : ℤ)
    (hord : ∀ k : ℤ, k • G0 = 0 ↔ r ∣ k) :
    (∀ (P1 P2 : G) (i j : ℕ), iterF f i P1 = iterF f j P2 →
      ∀ k : ℕ, iterF f (i + k) P1 = iterF f (j + k) P2 ∧
        (isDP (iterF f (i + k) P1) ↔ isDP (iterF f (j + k) P2))) ∧
    (∀ (x α1 β1 α2 β2 invDb : ℤ),
      α1 • G0 + β1 • (x • G0) = α2 • G0 + β2 • (x • G0) →
      r ∣ (invDb * (β1 - β2) - 1) →
      let xHat := invDb * (α2 - α1)
      x • G0 = xHat • G0 ∧ r ∣ (x - xHat)) := by
  have hrG : r • G0 = 0 := (hord r).mpr (dvd_refl r)
  have hkill : ∀ (m : ℤ), r ∣ (m - 1) → m • G0 = G0 := fun m ⟨u, hu⟩ => by
    have hm : m = 1 + u * r := by
      calc m = (m - 1) + 1 := by ring
        _ = r * u + 1 := by rw [hu]
        _ = 1 + u * r := by ring
    rw [hm, add_zsmul, one_zsmul, mul_zsmul, hrG, zsmul_zero, add_zero]
  constructor
  · intro P1 P2 i j hcol k
    have hmerge : iterF f (i + k) P1 = iterF f (j + k) P2 := by
      induction k with
      | zero => exact hcol
      | succ n ih =>
        have h1 : i + (n + 1) = (i + n) + 1 := by omega
        have h2 : j + (n + 1) = (j + n) + 1 := by omega
        rw [h1, h2]; unfold iterF; rw [ih]
    exact ⟨hmerge, by rw [hmerge]⟩
  · intro x α1 β1 α2 β2 invDb hcol hinv
    dsimp only
    have hlin : ((β1 - β2) * x) • G0 = (α2 - α1) • G0 := by
      have h0 : α1 • G0 + β1 • (x • G0) - (α2 • G0 + β2 • (x • G0)) = 0 := by rw [hcol, sub_self]
      rw [sub_zsmul, sub_mul, sub_zsmul, mul_zsmul, mul_zsmul]
      calc β1 • (x • G0) + -(β2 • (x • G0))
          = (α1 • G0 + β1 • (x • G0) - (α2 • G0 + β2 • (x • G0))) + (α2 • G0 + -(α1 • G0)) := by abel
        _ = 0 + (α2 • G0 + -(α1 • G0)) := by rw [h0]
        _ = α2 • G0 + -(α1 • G0) := zero_add _
    have hx : x • G0 = (invDb * (α2 - α1)) • G0 := by
      calc x • G0 = x • ((invDb * (β1 - β2)) • G0) := by rw [hkill _ hinv]
        _ = invDb • (((β1 - β2) * x) • G0) := by
              rw [← mul_zsmul, ← mul_zsmul, show x * (invDb * (β1 - β2)) = invDb * ((β1 - β2) * x) by ring]
        _ = invDb • ((α2 - α1) • G0) := by rw [hlin]
        _ = (invDb * (α2 - α1)) • G0 := (mul_zsmul G0 invDb (α2 - α1)).symm
    refine ⟨hx, ?_⟩
    apply (hord _).mp
    rw [sub_zsmul, hx]; abel

end B40G_1
