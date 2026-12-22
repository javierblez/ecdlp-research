import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B34G_2

/-- Schnorr & ECDSA Exact Private-Key and Nonce Recovery under Any Affine Nonce Relation
    `k2 = α * k1 + β` (Nonce Reuse, Counter Nonces, LCG PRNGs) over ANY `Field F`. -/
theorem schnorr_and_ecdsa_affine_nonce_key_recovery {F : Type*} [Field F]
    (x k1 k2 α β c1 c2 s1 s2 z1 z2 r1 r2 : F)
    (hrel : k2 = α * k1 + β) :
    (s1 = k1 + c1 * x → s2 = k2 + c2 * x → c2 - α * c1 ≠ 0 →
      x = (s2 - α * s1 - β) / (c2 - α * c1) ∧ k1 = s1 - c1 * x) ∧
    (s1 * k1 = z1 + r1 * x → s2 * k2 = z2 + r2 * x →
      s1 ≠ 0 → α * r1 * s2 - r2 * s1 ≠ 0 →
      x = (z2 * s1 - α * z1 * s2 - β * s1 * s2) / (α * r1 * s2 - r2 * s1) ∧
      k1 = (z1 + r1 * x) / s1) := by
  constructor
  · intro hs1 hs2 hden
    have hx : x = (s2 - α * s1 - β) / (c2 - α * c1) := by
      set d := c2 - α * c1
      have hd : d ≠ 0 := hden
      field_simp [hd]
      rw [hs1, hs2, hrel]; dsimp only [d]; ring
    refine ⟨hx, ?_⟩
    rw [hs1]; ring
  · intro he1 he2 hs1 hden
    have hx : x = (z2 * s1 - α * z1 * s2 - β * s1 * s2) / (α * r1 * s2 - r2 * s1) := by
      set d := α * r1 * s2 - r2 * s1
      have hd : d ≠ 0 := hden
      field_simp [hd]
      have hz1 : z1 = s1 * k1 - r1 * x := by rw [he1]; ring
      have hz2 : z2 = s2 * (α * k1 + β) - r2 * x := by rw [← hrel, he2]; ring
      rw [hz1, hz2]; dsimp only [d]; ring
    refine ⟨hx, ?_⟩
    field_simp [hs1]
    calc k1 * s1 = s1 * k1 := mul_comm _ _
      _ = z1 + r1 * x := he1

end B34G_2
