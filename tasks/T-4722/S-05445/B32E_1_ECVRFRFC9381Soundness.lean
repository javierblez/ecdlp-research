import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B32E_1

/-- RFC 9381 Elliptic-Curve Verifiable Random Function (`ECVRF`) Chaum-Pedersen Completeness,
    Special-Soundness Witness Extraction & Deterministic Output Uniqueness Theorem over ANY
    `AddCommGroup G`. -/
theorem ecvrf_rfc9381_completeness_soundness_uniqueness {G : Type*} [AddCommGroup G]
    (G0 H Y Γ U V : G) (r sk k c c1 s1 c2 s2 u v : ℤ)
    (hrG : r • G0 = 0) (hrH : r • H = 0) (hrY : r • Y = 0) (hrΓ : r • Γ = 0)
    (hcop : u * (c1 - c2) + v * r = 1) :
    ((Y = sk • G0 → Γ = sk • H → U = k • G0 → V = k • H →
      (k + c * sk) • G0 - c • Y = U ∧ (k + c * sk) • H - c • Γ = V)) ∧
    ((s1 • G0 - c1 • Y = U → s2 • G0 - c2 • Y = U →
      s1 • H - c1 • Γ = V → s2 • H - c2 • Γ = V →
      let sk' := u * (s1 - s2)
      Y = sk' • G0 ∧ Γ = sk' • H ∧
      (∀ sk0 : ℤ, r ∣ (sk' - sk0) → Γ = sk0 • H))) := by
  constructor
  · intro hY hΓ hU hV
    subst hY hΓ hU hV
    constructor
    · rw [add_zsmul, mul_zsmul]; abel
    · rw [add_zsmul, mul_zsmul]; abel
  · intro h1G h2G h1H h2H
    dsimp only
    have hdiffG : (c1 - c2) • Y = (s1 - s2) • G0 := by
      have hsub : (s1 • G0 - c1 • Y) - (s2 • G0 - c2 • Y) = 0 := by rw [h1G, h2G, sub_self]
      have hre : (s1 - s2) • G0 - (c1 - c2) • Y = 0 := by
        calc (s1 - s2) • G0 - (c1 - c2) • Y
            = (s1 • G0 - c1 • Y) - (s2 • G0 - c2 • Y) := by rw [sub_zsmul, sub_zsmul]; abel
          _ = 0 := hsub
      exact (sub_eq_zero.mp hre).symm
    have hdiffH : (c1 - c2) • Γ = (s1 - s2) • H := by
      have hsub : (s1 • H - c1 • Γ) - (s2 • H - c2 • Γ) = 0 := by rw [h1H, h2H, sub_self]
      have hre : (s1 - s2) • H - (c1 - c2) • Γ = 0 := by
        calc (s1 - s2) • H - (c1 - c2) • Γ
            = (s1 • H - c1 • Γ) - (s2 • H - c2 • Γ) := by rw [sub_zsmul, sub_zsmul]; abel
          _ = 0 := hsub
      exact (sub_eq_zero.mp hre).symm
    have hY_ext : Y = (u * (s1 - s2)) • G0 := by
      calc Y = (1 : ℤ) • Y := (one_zsmul Y).symm
        _ = (u * (c1 - c2) + v * r) • Y := by rw [hcop]
        _ = u • ((c1 - c2) • Y) + v • (r • Y) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = u • ((s1 - s2) • G0) + v • 0 := by rw [hdiffG, hrY]
        _ = (u * (s1 - s2)) • G0 := by rw [zsmul_zero, add_zero, ← mul_zsmul]
    have hΓ_ext : Γ = (u * (s1 - s2)) • H := by
      calc Γ = (1 : ℤ) • Γ := (one_zsmul Γ).symm
        _ = (u * (c1 - c2) + v * r) • Γ := by rw [hcop]
        _ = u • ((c1 - c2) • Γ) + v • (r • Γ) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = u • ((s1 - s2) • H) + v • 0 := by rw [hdiffH, hrΓ]
        _ = (u * (s1 - s2)) • H := by rw [zsmul_zero, add_zero, ← mul_zsmul]
    refine ⟨hY_ext, hΓ_ext, ?_⟩
    intro sk0 ⟨q, hq⟩
    have hsk : u * (s1 - s2) = sk0 + q * r := by
      calc u * (s1 - s2) = (u * (s1 - s2) - sk0) + sk0 := by ring
        _ = r * q + sk0 := by rw [hq]
        _ = sk0 + q * r := by ring
    calc Γ = (u * (s1 - s2)) • H := hΓ_ext
      _ = (sk0 + q * r) • H := by rw [hsk]
      _ = sk0 • H + q • (r • H) := by rw [add_zsmul, mul_zsmul]
      _ = sk0 • H := by rw [hrH, zsmul_zero, add_zero]

end B32E_1
