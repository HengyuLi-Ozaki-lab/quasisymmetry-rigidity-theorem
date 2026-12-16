import ObstructW4h
import EliminateW4h
import ProfileW4h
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

theorem upper (h : Marked O A τ) : At O A 2 (high.eval τ) := by
  apply At.four (k:=1) h
  all_goals apply At.four (k:=0) h
  all_goals exact At.base h.mem _

theorem remainder (h : Marked O A τ) : At O A 3 (third.eval τ) := by
  apply At.four (k:=2) h
  all_goals apply At.four (k:=1) h
  all_goals apply At.four (k:=0) h
  all_goals exact At.base h.mem _

theorem Law.jump (h : Law O A r s τ)
    (eq : exact133 (check3 block Face4h.jump third)=true)
    (g : At O A 3 (lowG.eval τ)) (q : At O A 3 (lowQ.eval τ))
    (j : At O A 3 (lowJ.eval τ)) :
    At O A 3 ((τ 13)^4*candidate.eval τ+(τ 13)^5*high.eval τ) := by
  have p : At O A 3 (block.eval τ) := by
    rw [block,read_sub,read_sub]
    change At _ _ _ (τ 13*(sub (.mul mdq lowJ) (.mul mdj lowQ)).eval τ-
      alpha.eval τ*lowF.eval τ-beta.eval τ*lowG.eval τ)
    rw [read_sub]
    have v := (j.mul (member131 h.pts.mem mdq)).sub (q.mul (member131 h.pts.mem mdj))
    exact ((v.mul (h.pts.mem 13)).sub (h.start.mul (member131 h.pts.mem alpha))).sub
      (g.mul (member131 h.pts.mem beta))
  have u := h.reduce eq p (remainder h.pts)
  rw [show (τ 13)^5=(τ 13)^4*τ 13 by ring,show (τ 13)^4=(τ 13*τ 13)*(τ 13*τ 13) by ring]
  exact u

theorem detect {E x y : K} (na : A ≠ 0) (ne : E ≠ 0) (se : Reduces O E 0)
    (tiny : Tiny134 O (E^4) A) (v : At O A 2 y) (q : At O A 3 (E^4*x+E^5*y)) :
    Reduces O (x/A^2) 0 := by
  unfold At at q v
  have k := tiny.mul q
  have t := smallW4a se v
  unfold Tiny134 at *
  convert k.sub t using 1
  · change _ = (E^4*x+E^5*y)/A^3*A/E^4-E*y/A^2
    field_simp [ne,na]
    ring
  · rw [sub_self]

theorem alternative {E : K} (na : A ≠ 0) :
    E^4/A ∈ O ∨ Tiny134 O (E^4) A := by
  rcases O.mem_or_inv_mem (A/E^4) with m|m
  · have e := Reduces.self (⟨_,m⟩ : O)
    by_cases k : residue O ⟨_,m⟩ = 0
    · right
      rw [k] at e
      exact e
    · have u := as_member (e.inv k)
      change (A/E^4)⁻¹ ∈ O at u
      rw [inv_div] at u
      exact .inl u
  · rw [inv_div] at m
    exact .inl m

end Face4h
end QSR.Integration.Ord.AxisField.Lower

