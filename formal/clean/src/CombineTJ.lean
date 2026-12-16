import ConicTJ
import CombinedTH
import ActualTI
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
namespace CommonTJ
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps Local)

variable {χ c p w a b f : ℝ} {i : ℂ}

theorem conic (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) (closed : intrinsic h = L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (e : ∃ O, JointPoleW0l h O) :
    ∃ χ c p w a f : ℝ, χ≠0 ∧ Global h χ c ∧
      phase h χ p w a (C1 m χ p w)=realInclusion f := by
  obtain ⟨xi,nf,all⟩ := CommonTE.allWeak r rows ends modes e
  obtain ⟨n,c,g⟩ := CommonTH.combined r rows ends modes closed rank e
  let χ := CommonTH.residue m r
  let p := CommonTI.center m r χ
  let w := CommonTI.width m r χ
  have f : Global h χ c := g
  refine ⟨χ,c,p,w,C0 m χ c p w,?_⟩
  suffices q : ∃ u : ℝ, phase h χ p w (C0 m χ c p w) (C1 m χ p w)=realInclusion u by
    obtain ⟨j,v⟩ := q
    exact ⟨j,n,f,v⟩
  apply Spectrum0x.real_of_regular (invariant h χ p w (C0 m χ c p w) (C1 m χ p w))
  intro O co
  by_cases ik : k h∈O
  · exact finitePhase (h:=h) co ik (CommonTH.finite r rows closed rank xi co ik).1 _ _ _ _ _
  obtain ⟨i,u⟩ := CommonTF.local_at r co nf (all O co ik)
  have eq : CommonTF.chi m r=(χ:ℂ) := by
    unfold χ CommonTH.residue CommonTF.chi
    push_cast
    rfl
  rw [eq] at u
  exact f.conicAt n u (CommonTI.first r rows xi u)

end CommonTJ
end QSR.Integration.Ord.AxisField.Lower
