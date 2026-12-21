import Mathlib.Tactic.Ring

namespace B15F_2

def eNorm (a : ℤ × ℤ) : ℤ := a.1 ^ 2 - a.1 * a.2 + a.2 ^ 2
def eMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)

/-- Exact Eisenstein 6th power `π^6 = ((π^2)^3)` in `Z[ω]` (`ω^2 + ω + 1 = 0`). -/
def ePow6 (a : ℤ × ℤ) : ℤ × ℤ :=
  let a2 := eMul a a
  eMul a2 (eMul a2 a2)

/-- Exact cyclotomic factorization in `Z[ω]`: the product of `(π - u)` across all 6 units
    `u ∈ G_6 = {±1, ±ω, ±(1 + ω)}` equals `π^6 - 1` identically. -/
theorem eisenstein_prod_six_twists_eq_pow6_sub_one (c d : ℤ) :
    let p1 := (c - 1, d)
    let p2 := (c + 1, d)
    let p3 := (c, d - 1)
    let p4 := (c, d + 1)
    let p5 := (c - 1, d - 1)
    let p6 := (c + 1, d + 1)
    let pi6 := ePow6 (c, d)
    eMul (eMul (eMul p1 p2) (eMul p3 p4)) (eMul p5 p6) = (pi6.1 - 1, pi6.2) := by
  unfold ePow6 eMul
  dsimp only
  exact Prod.ext (by ring) (by ring)

/-- Exact sextic-extension group-order factorization theorem for ALL `j = 0` curves:
    the product of all 6 sextic-twist orders over `F_p` equals the exact sextic-extension
    group order `#E(F_{p^6}) = N(π^6 - 1)` identically over `ℤ`. -/
theorem j0_six_twist_product_eq_fp6_order (c d : ℤ) :
    let pi6 := ePow6 (c, d)
    eNorm (c - 1, d) * eNorm (c + 1, d) *
    eNorm (c, d - 1) * eNorm (c, d + 1) *
    eNorm (c - 1, d - 1) * eNorm (c + 1, d + 1) =
    eNorm (pi6.1 - 1, pi6.2) := by
  have hnm : ∀ a b : ℤ × ℤ, eNorm (eMul a b) = eNorm a * eNorm b := by
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩; unfold eNorm eMul; ring
  have hfac := eisenstein_prod_six_twists_eq_pow6_sub_one c d
  dsimp only at hfac
  calc eNorm (c - 1, d) * eNorm (c + 1, d) *
        eNorm (c, d - 1) * eNorm (c, d + 1) *
        eNorm (c - 1, d - 1) * eNorm (c + 1, d + 1)
      = ((eNorm (c - 1, d) * eNorm (c + 1, d)) * (eNorm (c, d - 1) * eNorm (c, d + 1))) *
        (eNorm (c - 1, d - 1) * eNorm (c + 1, d + 1)) := by ring
    _ = eNorm (eMul (eMul (eMul (c - 1, d) (c + 1, d)) (eMul (c, d - 1) (c, d + 1)))
          (eMul (c - 1, d - 1) (c + 1, d + 1))) := by simp only [hnm]
    _ = eNorm ((ePow6 (c, d)).1 - 1, (ePow6 (c, d)).2) := by rw [hfac]

end B15F_2
