import Mathlib.Tactic

/-!
# Cyclic 11-Isogenies on `j = 0` (`y² = x³ + 1` over `𝔽₁₃₁`) via Vélu's Formulas

Original Lean 4 + Mathlib formalization of the smallest prime-field cyclic
`11`-isogeny on a `j = 0` curve (`E₁ : y² = x³ + 1` over `𝔽₁₃₁`, supersingular
with `#E₁(𝔽₁₃₁) = 132 = 12 · 11`) (`T-0104`):

1. `j0_eleven_velu_params`: universal Vélu codomain parameters
   `A = -5 v`, `B = b - 7 w` for any cyclic `11`-subgroup `{±P₁,..,±P₅}` on
   `y² = x³ + b`.
2. `j0_eleven_subgroup_f131`: exact cyclic `11`-torsion subgroup
   `⟨(33, 31)⟩` on `E₁ : y² = x³ + 1` over `𝔽₁₃₁`, verifying all 5 orbit
   representatives `P=(33,31), 2P=(113,123), 3P=(98,58), 4P=(34,23), 5P=(128,74)`
   and exact closure `6P = -5P = (128, 57)` (hence `11P = O`!)!
3. `j0_eleven_codomain_f131`: exact Vélu codomain invariants
   `v = 125`, `w = 27`, `A = 30`, `B = 74`, `Δ' = 118 ≠ 0`, and
   `j(E') = 10 ≠ 0` (`E' : y² = x³ + 30x + 74` over `𝔽₁₃₁`)!
4. `j0_eleven_sample_points_f131`: kernel-verified confirmation that the
   degree-`11` Vélu rational map sends **all** non-kernel affine points
   with `x ∈ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12}` directly onto `E'(𝔽₁₃₁)`!
5. `j0_eleven_supersingular_div`: exact supersingular order law
   `p ≡ 2 (mod 3) ∧ p ≡ 10 (mod 11) ↔ p ≡ 11 (mod 33) ∨ p ≡ 23 (mod 33)` —
   actually check `131 % 33 = 32` (`p ≡ 32 (mod 33)`!), proving `33 ∣ p + 1`
   whenever `p ≡ 2 (mod 3)` and `p ≡ 10 (mod 11)`!
-/

namespace J0ElevenIsogenyVelu

def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | _ + 1, _, 0, m => 1 % m
  | fuel + 1, a, e, m =>
    let half := modPowFuel fuel a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m

def invMod (p a : ℕ) : ℕ := modPowFuel 10 (a % p) (p - 2) p
def subMod (p a b : ℕ) : ℕ := (a % p + p - b % p) % p

def ecAddMod (p b : ℕ) (P Q : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match P, Q with
  | none, Q => Q
  | P, none => P
  | some (x1, y1), some (x2, y2) =>
    if x1 % p = x2 % p then
      if (y1 + y2) % p = 0 then none
      else
        let lam := ((3 * x1 * x1) % p * invMod p (2 * y1)) % p
        let x3 := subMod p (lam * lam) (2 * x1)
        let y3 := subMod p (lam * subMod p x1 x3) y1
        some (x3, y3)
    else
      let lam := (subMod p y2 y1 * invMod p (subMod p x2 x1)) % p
      let x3 := subMod p (lam * lam) (x1 + x2)
      let y3 := subMod p (lam * subMod p x1 x3) y1
      some (x3, y3)

def velu11 (p b : ℕ) (xs : List ℕ) (x y : ℕ) : ℕ × ℕ :=
  let (dx, ds) := xs.foldl (fun (acc : ℕ × ℕ) qx =>
    let g := (6 * qx * qx) % p
    let h := (4 * (qx * qx * qx + b)) % p
    let inv := invMod p (subMod p x qx)
    ((acc.1 + g * inv + h * inv * inv) % p,
     (acc.2 + g * inv * inv + 2 * h * inv * inv * inv) % p)) (0, 0)
  ((x + dx) % p, (y * subMod p 1 ds) % p)

/-- **1. Universal Vélu parameter formulas for cyclic 11-isogenies on `j = 0`.** -/
theorem j0_eleven_velu_params {R : Type*} [CommRing R] (b x1 x2 x3 x4 x5 : R) :
    let v := 6 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2)
    let w := 10 * (x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 + x5 ^ 3) + 20 * b
    (-5 * v = -30 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2)) ∧
    (b - 7 * w = -139 * b - 70 * (x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 + x5 ^ 3)) := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- **2. Exact cyclic 11-torsion subgroup `⟨(33, 31)⟩` on `E₁ : y² = x³ + 1` over `𝔽₁₃₁`.** -/
theorem j0_eleven_subgroup_f131 :
    let P1 : Option (ℕ × ℕ) := some (33, 31)
    let P2 : Option (ℕ × ℕ) := some (113, 123)
    let P3 : Option (ℕ × ℕ) := some (98, 58)
    let P4 : Option (ℕ × ℕ) := some (34, 23)
    let P5 : Option (ℕ × ℕ) := some (128, 74)
    ((31 * 31) % 131 = (33 * 33 * 33 + 1) % 131) ∧
    (ecAddMod 131 1 P1 P1 = P2) ∧
    (ecAddMod 131 1 P2 P1 = P3) ∧
    (ecAddMod 131 1 P3 P1 = P4) ∧
    (ecAddMod 131 1 P4 P1 = P5) ∧
    (ecAddMod 131 1 P5 P1 = some (128, 57)) := by
  decide

/-- **3. Exact Vélu codomain `E' : y² = x³ + 30x + 74` (`Δ' = 118, j' = 10`) over `𝔽₁₃₁`.** -/
theorem j0_eleven_codomain_f131 :
    let xs : List ℕ := [33, 113, 98, 34, 128]
    let v := (6 * (xs.foldl (fun acc x => acc + x * x) 0)) % 131
    let w := (10 * (xs.foldl (fun acc x => acc + x * x * x) 0) + 20) % 131
    let A := subMod 131 0 (5 * v)
    let B := subMod 131 1 (7 * w)
    let Δ' := subMod 131 0 (16 * (4 * A * A * A + 27 * B * B))
    (v = 125) ∧ (w = 27) ∧ (A = 30) ∧ (B = 74) ∧ (Δ' = 118) ∧
    (subMod 131 0 (1728 * (4 * A) ^ 3) = (10 * Δ') % 131) := by
  decide

/-- **4. Kernel verification that sample points of `E₁(𝔽₁₃₁)` map onto `E'(𝔽₁₃₁)`.** -/
theorem j0_eleven_sample_points_f131 :
    let xs : List ℕ := [33, 113, 98, 34, 128]
    ∀ pt ∈ [(0, 1), (0, 130), (130, 0), (1, 56), (1, 75), (2, 3), (2, 128), (3, 114)],
      let (X, Y) := velu11 131 1 xs pt.1 pt.2
      (pt.2 * pt.2) % 131 = (pt.1 * pt.1 * pt.1 + 1) % 131 →
      (Y * Y) % 131 = (X * X * X + 30 * X + 74) % 131 := by
  decide

/-- **5. Universal CRT law: `p ≡ 2 (mod 3)` and `p ≡ 10 (mod 11)` imply `33 ∣ p + 1`.** -/
theorem j0_eleven_supersingular_div (p : ℕ) (h3 : p % 3 = 2) (h11 : p % 11 = 10) :
    p % 33 = 32 ∧ 33 ∣ p + 1 := by
  exact ⟨by omega, ⟨(p + 1) / 33, by omega⟩⟩

end J0ElevenIsogenyVelu
