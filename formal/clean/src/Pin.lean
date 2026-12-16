import Mathlib.Algebra.Field.ZMod
import PinLift
import PinList

/-! The Pinney aspect eliminants. These coefficient lists, rather than
the earlier irreducibility assertions, are the concrete inputs to Lean.
The link to the fourth and fifth order rows is not part of this module. -/
namespace QSR.Pin
open Polynomial
noncomputable section

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

theorem residues : reduce first = redFirst ∧ reduce second = redSecond := by
  exact ⟨by rfl, by rfl⟩

theorem degrees : π (integral first).leadingCoeff ≠ 0 ∧
    π (integral second).leadingCoeff ≠ 0 := by
  exact ⟨leading_ne _ (by decide +kernel), leading_ne _ (by decide +kernel)⟩

theorem coprime_mod23 :
    IsCoprime ((integral first).map π) ((integral second).map π) := by
  rw [integral_map,integral_map,residues.1,residues.2]
  refine ⟨reduced bezFirst,reduced bezSecond,?_⟩
  rw [← times_spec, ← times_spec, ← plus_spec]
  exact checked_spec witness checked

theorem exclude_pair {L : Type*} [Field L] [CharZero L] (F G : ℤ[X])
    (a : π F.leadingCoeff ≠ 0 ∧ π G.leadingCoeff ≠ 0)
    (b : IsCoprime (F.map π) (G.map π))
    (x : L) (h₁ : aeval x F = 0) (h₂ : aeval x G = 0) : False := by
  have gn : G ≠ 0 := by
    intro eq
    have h := a.2
    rw [eq,leadingCoeff_zero,map_zero] at h
    exact h rfl
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact exclude π a.1 gn b x h₁ h₂

/-- No common zero of the two stripped integer eliminants over any
characteristic-zero field. No irreducible factorization oracle is used. -/
theorem no_common {L : Type*} [Field L] [CharZero L] (x : L)
    (h₁ : aeval x (integral first) = 0)
    (h₂ : aeval x (integral second) = 0) : False :=
  exclude_pair (integral first) (integral second) degrees coprime_mod23 x h₁ h₂

end
end QSR.Pin
