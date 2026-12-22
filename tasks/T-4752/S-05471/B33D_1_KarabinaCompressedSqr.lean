import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

namespace B33D_1

def proj4 {R : Type*} (f : (R × R × R) × (R × R × R)) : R × R × R × R :=
  let ((_, g1, g2), (h0, _, h2)) := f
  (g1, g2, h0, h2)

/-- Karabina (2013) 4-element compressed cyclotomic squaring (ONLY 2 `F_{p^4}` squarings!). -/
def karabinaSqr4 {R : Type*} [CommRing R] (xi : R) (c : R × R × R × R) : R × R × R × R :=
  let (g1, g2, h0, h2) := c
  (3 * (h0 ^ 2 + xi * g2 ^ 2) - 2 * g1,
   3 * (g1 ^ 2 + xi * h2 ^ 2) - 2 * g2,
   3 * xi * (2 * g1 * h2) + 2 * h0,
   3 * (2 * h0 * g2) + 2 * h2)

/-- Full 6-element Granger-Scott cyclotomic squaring in `G_{Φ_6}(F_{p^{12}})`. -/
def grangerScottSqr {R : Type*} [CommRing R] (xi : R)
    (f : (R × R × R) × (R × R × R)) : (R × R × R) × (R × R × R) :=
  let ((g0, g1, g2), (h0, h1, h2)) := f
  ((3 * (g0 ^ 2 + xi * h1 ^ 2) - 2 * g0,
    3 * (h0 ^ 2 + xi * g2 ^ 2) - 2 * g1,
    3 * (g1 ^ 2 + xi * h2 ^ 2) - 2 * g2),
   (3 * xi * (2 * g1 * h2) + 2 * h0,
    3 * (2 * g0 * h1) + 2 * h1,
    3 * (2 * h0 * g2) + 2 * h2))

/-- Karabina (2013) 4-Element Compressed Cyclotomic Squaring Commutation, `k`-Fold Iteration &
    Conjugation Symmetry Theorem over ANY `CommRing R`. -/
theorem karabina_compressed_cyclotomic_squaring {R : Type*} [CommRing R] (xi : R) :
    (∀ f, proj4 (grangerScottSqr xi f) = karabinaSqr4 xi (proj4 f)) ∧
    (∀ (k : ℕ) (f : (R × R × R) × (R × R × R)),
      proj4 ((grangerScottSqr xi)^[k] f) = (karabinaSqr4 xi)^[k] (proj4 f)) ∧
    (∀ g1 g2 h0 h2 : R,
      let (g1', g2', h0', h2') := karabinaSqr4 xi (g1, g2, h0, h2)
      karabinaSqr4 xi (g1, g2, -h0, -h2) = (g1', g2', -h0', -h2')) := by
  have hstep : ∀ f, proj4 (grangerScottSqr xi f) = karabinaSqr4 xi (proj4 f) := by
    rintro ⟨⟨g0, g1, g2⟩, ⟨h0, h1, h2⟩⟩
    unfold proj4 grangerScottSqr karabinaSqr4; rfl
  refine ⟨hstep, ?_, ?_⟩
  · intro k
    induction k with
    | zero => intro f; rfl
    | succ m ih =>
      intro f
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  · intro g1 g2 h0 h2
    unfold karabinaSqr4; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

end B33D_1
