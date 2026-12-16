import DivW4h
import TransferW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

variable {O : ValuationSubring K} {τ σ : ℕ → K} {M : IntermediateField ℂ K} {A E r s x y : K}

theorem sharper (h : Law O A r s τ) (na : A ≠ 0) (ne : τ 13 ≠ 0)
    (a : A/τ 13 ∈ O) (a0 : At O A 3 (at0.eval τ/τ 13))
    (g : At O A 3 (lowG.eval τ)) (q : At O A 3 (lowQ.eval τ))
    (j : At O A 3 (lowJ.eval τ)) :
    At O A 3 (((τ 13)^4*candidate.eval τ+(τ 13)^5*high.eval τ)/τ 13) := by
  obtain ⟨u,v⟩ := linM h.pts h.sq
  have b : At O A 3 (block.eval τ/τ 13) := by
    rw [block,read_sub,read_sub,sub_div,sub_div]
    change At _ _ _ (τ 13*(sub (.mul mdq lowJ) (.mul mdj lowQ)).eval τ/τ 13-
      alpha.eval τ*lowF.eval τ/τ 13-beta.eval τ*lowG.eval τ/τ 13)
    rw [read_sub,mul_div_cancel_left₀ _ ne]
    have w := (j.mul (member131 h.pts.mem mdq)).sub (q.mul (member131 h.pts.mem mdj))
    exact (w.sub (scaled na a u h.start)).sub (scaled na a v g)
  have t : At O A 3 (third.eval τ/τ 13) := by
    have e := exact_spec133 h.sq _ verifies
    rw [read_sub] at e
    rw [sub_eq_zero.mp e]
    change At _ _ _ ((at0.eval τ+τ 13*fourth.eval τ)/τ 13)
    rw [add_div,mul_div_cancel_left₀ _ ne]
    exact a0.add (fourthM h.pts)
  have jmp := exact_spec133 h.sq _ obstruct
  rw [check3,read_sub,read_sub] at jmp
  have d := congrArg (fun x => x/τ 13) (sub_eq_zero.mp jmp)
  dsimp only at d
  rw [sub_div] at d
  rw [show (τ 13)^5=(τ 13)^4*τ 13 by ring,show (τ 13)^4=(τ 13*τ 13)*(τ 13*τ 13) by ring]
  exact b.chain d t

end Face4h
end QSR.Integration.Ord.AxisField.Lower

