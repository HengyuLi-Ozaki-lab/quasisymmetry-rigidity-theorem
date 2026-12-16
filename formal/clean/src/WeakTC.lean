import LawTC
import LabelsTC
import FinalTB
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
namespace CommonTC
open FaceZ





def Weak (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (co : ConstantsIn O) : Prop :=
  JointPoleW0l h O ∧
  ClockW0j h O (X h)⁻¹ 2 ∧ Reduces O ((X h)⁻¹*W h) (-2) ∧
  Reduces O ((X h)⁻¹*k h^2) (5184*(putConstant co (m.a:ℂ))^4/
    putConstant co (forceW0m m r:ℂ)) ∧
  ∃ i : ℂ, i^2= -1 ∧ Reduces O ((X h)⁻¹*torque h) (-3*putConstant co i) ∧
    Reduces O (CommonTB.shift h i/((X h)⁻¹*k h^2)) (5/96*putConstant co i)

theorem weak (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (joint : JointPoleW0l h O) : Weak h r O co := by
  letI : CharZero (ResidueField O) := co.characteristic
  have b := boundsW0k h r rows ends
  obtain ⟨_,nf,all⟩ := forcedW0m r rows (peakW0l r rows ends b) ⟨O,joint⟩
  obtain ⟨p,_,_,q⟩ := all O joint
  obtain ⟨g,_⟩ := p
  have h2 : ((2:ℚ):ResidueField O)=2 := by norm_num
  rw [h2] at g
  have nz := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr nf)
  have f : Reduces O (realInclusion (forceW0m m r)) _ := co.specialize (forceW0m m r:ℂ)
  have s := q.div f nz
  rw [mul_div_cancel_right₀ _ (f.nonzero nz)] at s
  have xo : X h∉O := by
    intro m
    exact joint.2.2.2 (by rw [div_eq_mul_inv];exact O.toSubring.mul_mem m (as_member g.st))
  have hc := CommonTA.classify r rows g.toClockW0j (b O co joint.2.1 xo).1 g.bw
  obtain ⟨_,i,Y,hi,rt,ry,_,eq⟩ := CommonTB.actual r rows g.toClockW0j g.bw hc g.sk
  refine ⟨joint,g.toClockW0j,g.bw,s,i,hi,?_,?_⟩
  · convert rt using 1
    ring
  · convert ry using 1
    linear_combination -eq/1152

def Test (h : Ready u m) (r : Remaining) : Prop :=
  (∃ O, JointPoleW0l h O) →
    Bound0y.tag m r= -31/2 ∧ forceW0m m r≠0 ∧
    ∀ O : ValuationSubring K, ∀ co : ConstantsIn O, k h∉O →
      Weak h r O co ∨ (X h∈O ∧ torque h∉O ∧
        ∃ w x t, Equal0v.Stationary h r O co w x t ∧ x≠0 ∧ t≠0 ∧
          (x=w ∨ (2*t^2*w+9*x-4*w=0 ∧ (16*x=7*w ∨ 3*x=2*w))))

theorem test (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) : Test h r := by
  intro e
  have b := boundsW0k h r rows ends
  obtain ⟨a,nf,_⟩ := forcedW0m r rows (peakW0l r rows ends b) e
  rw [xi] at a
  refine ⟨by linarith,nf,?_⟩
  intro O co out
  by_cases ok : X h∈O
  · right
    have st := Static0z.restriction rows (Bound0y.consequences rows ends (Spectrum0x.tangent modes))
    have nt : torque h∉O := fun it => nf (tangent_zero r (st O co out ok it))
    obtain ⟨w,x,t,u,nx,ms⟩ := modes O co out ok
    exact ⟨ok,nt,w,x,t,u,nx,ms.resolve_left (fun m => nt m.2.1)⟩
  have wo : W h∉O := fun iw => nf (strong_zero r rows ends co ⟨out,ok,iw⟩)
  have xo : X h/k h∉O := fun ix => nf (Law r rows ends co out wo ix).1
  exact .inl (weak r rows ends co ⟨co,out,wo,xo⟩)

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
