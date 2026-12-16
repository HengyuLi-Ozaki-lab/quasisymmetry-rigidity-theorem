import JumpW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

variable {O : ValuationSubring K} {τ : ℕ → K} {A r s : K}

theorem detect3 {E x y : K} (na : A ≠ 0) (ne : E ≠ 0) (se : Reduces O E 0)
    (tiny : Tiny134 O (E^3) A) (v : At O A 2 y) (q : At O A 3 ((E^4*x+E^5*y)/E)) :
    Reduces O (x/A^2) 0 := by
  unfold At at q v
  have k := tiny.mul q
  have t := smallW4a se v
  unfold Tiny134 at *
  convert k.sub t using 1
  · change _ = (E^4*x+E^5*y)/E/A^3*A/E^3-E*y/A^2
    field_simp [ne,na]
    ring
  · rw [sub_self]

theorem alternative3 {E : K} (na : A ≠ 0) :
    E^3/A ∈ O ∨ Tiny134 O (E^3) A := by
  rcases O.mem_or_inv_mem (A/E^3) with m|m
  · have e := Reduces.self (⟨_,m⟩ : O)
    by_cases k : residue O ⟨_,m⟩ = 0
    · right
      rw [k] at e
      exact e
    · have u := as_member (e.inv k)
      change (A/E^3)⁻¹ ∈ O at u
      rw [inv_div] at u
      exact .inl u
  · rw [inv_div] at m
    exact .inl m

end Face4h
end QSR.Integration.Ord.AxisField.Lower

