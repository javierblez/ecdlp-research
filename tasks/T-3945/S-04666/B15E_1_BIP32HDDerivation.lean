import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B15E_1

/-- BIP-32 non-hardened public key derivation along an arbitrary tweak path `ts : List ℤ`. -/
def pubDerive {G : Type*} [AddCommGroup G] (P : G) (X : G) : List ℤ → G
  | [] => X
  | t :: ts => pubDerive P (X + t • P) ts

/-- BIP-32 non-hardened private key derivation along the same tweak path `ts : List ℤ`. -/
def privDerive (x : ℤ) : List ℤ → ℤ
  | [] => x
  | t :: ts => privDerive (x + t) ts

/-- Exact watch-only soundness of Bitcoin BIP-32 non-hardened derivation over ANY `AddCommGroup G`:
    deriving public keys from `X = x•P` matches multiplying the derived private key by `P`. -/
theorem bip32_watch_only_soundness {G : Type*} [AddCommGroup G] (P : G) :
    ∀ (ts : List ℤ) (x : ℤ), pubDerive P (x • P) ts = privDerive x ts • P
  | [], _ => rfl
  | t :: ts, x => by
    simp only [pubDerive, privDerive]
    rw [← add_zsmul]
    exact bip32_watch_only_soundness P ts (x + t)

/-- BIP-32 non-hardened master-key leakage theorem: `privDerive x ts = x + ts.sum`, so leaking
    a single non-hardened child private key together with the public chain tweaks recovers `x`. -/
theorem bip32_child_leak_recovers_master :
    ∀ (ts : List ℤ) (x : ℤ), privDerive x ts = x + ts.sum ∧ privDerive x ts - ts.sum = x
  | [], x => by simp [privDerive]
  | t :: ts, x => by
    have ih := bip32_child_leak_recovers_master ts (x + t)
    simp only [privDerive, List.sum_cons]
    exact ⟨by omega, by omega⟩

end B15E_1
