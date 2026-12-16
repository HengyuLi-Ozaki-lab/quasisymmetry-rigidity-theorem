import GlobalTF
import FinalTG
import Final0af
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTH
open FaceZ





open Time0s Time0t EndW0r CommonTB
variable {w x t : ℂ} {r : Remaining}


open CommonTF

noncomputable def residue (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  -2592*m.a^4/forceW0m m r

theorem eq_turn (m : Mark Ω B Ψ) (r : Remaining) :
    turn (chi m r) = realInclusion (residue m r) := by
  change algebraMap ℂ K (chi m r) = algebraMap ℂ K (residue m r:ℂ)
  apply congrArg (algebraMap ℂ K)
  unfold chi residue
  push_cast <;> rfl

theorem finite (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h = L h 3) (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (xi : Bound0y.tag m r= -31/2)
    (co : ConstantsIn O) (ik : k h∈O) : δ (U₀ h)∈O ∧ mass h∈O := by
  obtain ⟨κ,red⟩ := EqualAD.datum _ ik
  by_cases t : κ=0
  · rw [t] at red
    obtain ⟨_,gen⟩ := generator h closed
    exact (Small0af.finite_zero gen rank r rows co red).symm
  have y := unitMass r rows closed rank xi co red t
  exact ⟨(CommonTG.atUnit r rows closed rank co red t y).2.2,y⟩

theorem combined (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) (closed : intrinsic h = L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (e : ∃ O, JointPoleW0l h O) :
    residue m r ≠ 0 ∧
    ∃ c : ℝ, δ (U₀ h)+2*mass h-U₀ h^2/realInclusion (residue m r) = realInclusion c := by
  obtain ⟨xi,nf,_⟩ := CommonTE.allWeak r rows ends modes e
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ m.a_ne)) nf,?_⟩
  rw [←eq_turn]
  exact global_of_finite r rows ends modes e (fun _ => finite r rows closed rank xi)

end CommonTH
end QSR.Integration.Ord.AxisField.Lower
