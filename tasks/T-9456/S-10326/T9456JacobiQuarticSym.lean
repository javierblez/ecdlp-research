import Mathlib.Tactic

/-!
# T-9456 (`ECDLP.R1073.H1`): Jacobi Quartic Sign Symmetries and Neutral Point `(0, 1)`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R1073` (Wave `R1073` on `T-0001`):
1. Exact reduction contract `ECDLP.R1073.H1` over any `[CommRing R]` (purely constructive):
   if `v^2 = u^4 + 2*a*u^2 + 1`, then `(-u, v)`, `(u, -v)`, and `(0, 1)` all satisfy
   `V^2 = U^4 + 2*a*U^2 + 1`.
2. Full Klein four-group `V_4` of sign symmetries `{id, (-u, v), (u, -v), (-u, -v)}`,
   involution/commutativity laws, exact `u = 0` classification `{(0, 1), (0, -1)}`,
   4-orbit distinctness for `u ≠ 0, v ≠ 0, 2 ≠ 0`, weighted projective `(U : V : Z)` closure,
   exact degree-2 map `(u, v) ↦ (u^2, u*v)` onto the Montgomery curve `Y^2 = X^3 + 2*a*X^2 + X`,
   and Billet–Joye unified addition compatibility with `(0, 1)` and `(0, -1)`.
-/

namespace ECDLP.R1073

/-- Affine Jacobi quartic curve predicate `J_a : v^2 = u^4 + 2*a*u^2 + 1`. -/
def OnJQ {R : Type*} [CommRing R] (a u v : R) : Prop :=
  v ^ 2 = u ^ 4 + 2 * a * u ^ 2 + 1

/-- Weighted projective Jacobi quartic curve predicate `V^2 = U^4 + 2*a*U^2*Z^2 + Z^4`. -/
def OnJQProj {R : Type*} [CommRing R] (a U V Z : R) : Prop :=
  V ^ 2 = U ^ 4 + 2 * a * U ^ 2 * Z ^ 2 + Z ^ 4

/-- Sign symmetry maps on `J_a`: negation `sigU(u, v) = (-u, v)`, `sigV(u, v) = (u, -v)`,
and 2-torsion translation `sigUV(u, v) = (-u, -v)`. -/
def sigU {R : Type*} [CommRing R] (P : R × R) : R × R := (-P.1, P.2)
def sigV {R : Type*} [CommRing R] (P : R × R) : R × R := (P.1, -P.2)
def sigUV {R : Type*} [CommRing R] (P : R × R) : R × R := (-P.1, -P.2)

/-- Exact reduction contract `ECDLP.R1073.H1`: over any `[CommRing R]`, if `(u, v)` satisfies
`v^2 = u^4 + 2*a*u^2 + 1`, then `(-u, v)`, `(u, -v)`, and `(0, 1)` all satisfy the Jacobi quartic
equation `V^2 = U^4 + 2*a*U^2 + 1`. -/
theorem H1 {R : Type*} [CommRing R] (a u v : R)
    (h : v ^ 2 = u ^ 4 + 2 * a * u ^ 2 + 1) :
    v ^ 2 = (-u) ^ 4 + 2 * a * (-u) ^ 2 + 1 ∧
    (-v) ^ 2 = u ^ 4 + 2 * a * u ^ 2 + 1 ∧
    (1 : R) ^ 2 = (0 : R) ^ 4 + 2 * a * (0 : R) ^ 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h
  · linear_combination h
  · ring

/-- Full Klein-4 sign closure: all four `(±u, ±v)` points plus `(0, 1)` and `(0, -1)` lie on `J_a`. -/
theorem jq_klein4_closure {R : Type*} [CommRing R] {a u v : R} (h : OnJQ a u v) :
    OnJQ a (-u) v ∧ OnJQ a u (-v) ∧ OnJQ a (-u) (-v) ∧
    OnJQ a 0 1 ∧ OnJQ a 0 (-1) := by
  unfold OnJQ at h ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h
  · linear_combination h
  · linear_combination h
  · ring
  · ring

/-- Klein four-group `V_4` algebraic laws: involutions and commutativity of `sigU, sigV, sigUV`. -/
theorem jq_klein4_group_laws {R : Type*} [CommRing R] (P : R × R) :
    sigU (sigU P) = P ∧
    sigV (sigV P) = P ∧
    sigUV (sigUV P) = P ∧
    sigU (sigV P) = sigUV P ∧
    sigV (sigU P) = sigUV P := by
  rcases P with ⟨u, v⟩
  unfold sigU sigV sigUV
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> ring

/-- Exact classification of `u = 0` points on `J_a` over any `[Field F]`:
`OnJQ a 0 v ↔ v = 1 ∨ v = -1`. -/
theorem jq_u_zero_iff {F : Type*} [Field F] (a v : F) :
    OnJQ a 0 v ↔ v = 1 ∨ v = -1 := by
  unfold OnJQ
  constructor
  · intro hv
    have hfac : (v - 1) * (v + 1) = 0 := by linear_combination hv
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; linear_combination h2
  · rintro (rfl | rfl) <;> ring

/-- Pairwise distinctness of the 4-element Klein-4 orbit `{(u,v), (-u,v), (u,-v), (-u,-v)}`
whenever `2 ≠ 0`, `u ≠ 0`, and `v ≠ 0` over any `[Field F]`. -/
theorem jq_klein4_orbit_distinct {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u, v) ≠ (-u, v) ∧ (u, v) ≠ (u, -v) ∧ (u, v) ≠ (-u, -v) ∧
    (-u, v) ≠ (u, -v) ∧ (-u, v) ≠ (-u, -v) ∧ (u, -v) ≠ (-u, -v) := by
  have hun : u ≠ -u := by
    intro h
    have : (2 : F) * u = 0 := by linear_combination h
    exact hu ((mul_eq_zero.mp this).resolve_left h2)
  have hvn : v ≠ -v := by
    intro h
    have : (2 : F) * v = 0 := by linear_combination h
    exact hv ((mul_eq_zero.mp this).resolve_left h2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hun (congrArg Prod.fst h)
  · intro h; exact hvn (congrArg Prod.snd h)
  · intro h; exact hun (congrArg Prod.fst h)
  · intro h; exact hun (congrArg Prod.fst h).symm
  · intro h; exact hvn (congrArg Prod.snd h)
  · intro h; exact hun (congrArg Prod.fst h)

/-- Weighted projective scaling invariance `(U, V, Z) ↦ (t*U, t^2*V, t*Z)` and sign closure. -/
theorem jqProj_scale_and_signs {R : Type*} [CommRing R] {a U V Z : R} (t : R)
    (h : OnJQProj a U V Z) :
    OnJQProj a (t * U) (t ^ 2 * V) (t * Z) ∧
    OnJQProj a (-U) V Z ∧ OnJQProj a U (-V) Z ∧ OnJQProj a (-U) (-V) Z ∧
    OnJQProj a 0 1 1 ∧ OnJQProj a 0 (-1) 1 := by
  unfold OnJQProj at h ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination t ^ 4 * h
  · linear_combination h
  · linear_combination h
  · linear_combination h
  · ring
  · ring

/-- Exact degree-2 map from Jacobi quartic `J_a : v^2 = u^4 + 2*a*u^2 + 1` to the Montgomery curve
`M_{2a} : Y^2 = X^3 + 2*a*X^2 + X` via `(X, Y) = (u^2, u*v)`, sending `(-u, v)` to negation `(X, -Y)`
and leaving `(-u, -v)` invariant. -/
theorem jq_to_montgomery_map {R : Type*} [CommRing R] {a u v : R} (h : OnJQ a u v) :
    (u * v) ^ 2 = (u ^ 2) ^ 3 + 2 * a * (u ^ 2) ^ 2 + u ^ 2 ∧
    ((-u) ^ 2, (-u) * v) = (u ^ 2, -(u * v)) ∧
    ((-u) ^ 2, (-u) * (-v)) = (u ^ 2, u * v) := by
  unfold OnJQ at h
  refine ⟨?_, ?_, ?_⟩
  · linear_combination u ^ 2 * h
  · ext <;> ring
  · ext <;> ring

/-- Billet–Joye unified addition compatibility with neutral `(0, 1)` and order-2 `(0, -1)`:
adding `(0, 1)` fixes `(u, v)`, and adding `(0, -1)` acts as the sign symmetry `(-u, -v)`. -/
theorem jq_billet_joye_neutral_and_2tor {F : Type*} [Field F] (a u v : F) :
    ((u * 1 + 0 * v) / (1 - u ^ 2 * 0 ^ 2) = u ∧
      ((1 + u ^ 2 * 0 ^ 2) * (v * 1 + 2 * a * u * 0) + 2 * u * 0 * (u ^ 2 + 0 ^ 2)) /
        (1 - u ^ 2 * 0 ^ 2) ^ 2 = v) ∧
    ((u * (-1) + 0 * v) / (1 - u ^ 2 * 0 ^ 2) = -u ∧
      ((1 + u ^ 2 * 0 ^ 2) * (v * (-1) + 2 * a * u * 0) + 2 * u * 0 * (u ^ 2 + 0 ^ 2)) /
        (1 - u ^ 2 * 0 ^ 2) ^ 2 = -v) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp

end ECDLP.R1073
