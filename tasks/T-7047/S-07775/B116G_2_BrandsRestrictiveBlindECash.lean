import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B116G_2

/-- `Brands` (CRYPTO 1993) Restrictive Blind Signatures & Anonymous `e-Cash`:
    Restrictive Representation Invariance, Blind Issuance & Double-Spending Identity Extraction Theorem. -/
theorem brands_restrictive_blind_ecash
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (x u1 s : F) (G1 G2 : Gp),
      let I := smul u1 G1
      let A := I + G2
      let A' := smul s A
      let z := smul x A
      let z' := smul s z
      A' = smul (s * u1) G1 + smul s G2 ∧
      z' = smul x A') ∧
    (∀ (x w s u u_inv v c' : F) (G A : Gp),
      u * u_inv = 1 →
      let PK := smul x G
      let A' := smul s A
      let z := smul x A
      let z' := smul s z
      let a := smul w G
      let b := smul w A
      let a' := smul u a + smul v G
      let b' := smul (s * u) b + smul v A'
      let c := u_inv * c'
      let r := c * x + w
      let r' := u * r + v
      smul r' G = smul c' PK + a' ∧
      smul r' A' = smul c' z' + b') ∧
    (∀ (u1 s w1 w2 d1 d2 s_diff_inv : F) (G1 G2 : Gp),
      let I := smul u1 G1
      let A' := smul (s * u1) G1 + smul s G2
      let a0 := smul w1 G1 + smul w2 G2
      let r11 := d1 * (s * u1) + w1
      let r21 := d1 * s + w2
      let r12 := d2 * (s * u1) + w1
      let r22 := d2 * s + w2
      (r21 - r22) * s_diff_inv = 1 →
      smul r11 G1 + smul r21 G2 = smul d1 A' + a0 ∧
      smul r12 G1 + smul r22 G2 = smul d2 A' + a0 ∧
      smul ((r11 - r12) * s_diff_inv) G1 = I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u1 s G1 G2 I A A' z z'
    constructor
    · dsimp only [A', A, I]; rw [haddR, ← hmul]
    · dsimp only [z', z, A']; rw [← hmul, ← hmul, mul_comm s x]
  · intro x w s u u_inv v c' G A hu PK A' z z' a b a' b' c r r'
    have huc : u * (u_inv * c' * x + w) = c' * x + u * w := by
      calc u * (u_inv * c' * x + w) = (u * u_inv) * (c' * x) + u * w := by ring
        _ = 1 * (c' * x) + u * w := by rw [hu]
        _ = c' * x + u * w := by ring
    constructor
    · dsimp only [r', r, c, PK, a', a]
      rw [huc, haddL, haddL, hmul c' x G, hmul u w G]; abel
    · dsimp only [r', r, c, A', z', z, b', b]
      rw [huc, haddL, haddL, ← hmul, ← hmul, ← hmul, ← hmul, ← hmul, ← hmul]
      have h1 : c' * x * s = c' * s * x := by ring
      have h2 : u * w * s = s * u * w := by ring
      rw [h1, h2]; abel
  · intro u1 s w1 w2 d1 d2 s_diff_inv G1 G2 I A' a0 r11 r21 r12 r22 hsdiff
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [r11, r21, A', a0]
      rw [haddL, haddL, haddR, ← hmul, ← hmul]; abel
    · dsimp only [r12, r22, A', a0]
      rw [haddL, haddL, haddR, ← hmul, ← hmul]; abel
    · dsimp only [I]
      congr 1
      calc (r11 - r12) * s_diff_inv
          = u1 * ((r21 - r22) * s_diff_inv) := by dsimp only [r11, r12, r21, r22]; ring
        _ = u1 * 1 := by rw [hsdiff]
        _ = u1 := mul_one _

end B116G_2
