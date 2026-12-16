import NonzeroAA
import FinishZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LiftAA
open FaceZ



def Bounded (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  Scales h r O ∧ torque h/k h ∈ O

theorem bound (r : Remaining) (rows : FieldRows h r)
    (tw : Transcendental ℂ (W h)) (fin : CurvatureTwo h)
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : Scales h r O) : Bounded h r O := by
  refine ⟨g,?_⟩
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  obtain ⟨w,x,y,d,f,rw,_,_,_,_,alt⟩ := g.2 co
  rcases alt with mt|⟨mt,⟨p,_⟩|⟨p,_⟩|⟨sm,su,_,_,_,limit⟩⟩
  · rw [div_eq_mul_inv]
    exact O.toSubring.mul_mem mt (as_member st)
  · exact p
  · exact as_member p
  · have nt : torque h≠0 := by intro eq;rw [eq] at mt;exact mt O.zero_mem
    have sv : Reduces O (vA h) 0 := by simpa only [vA,zero_pow (by decide : 2 ≠ 0)] using sm.pow 2
    obtain ⟨split,force⟩ := prepare r rows nt tw
    exact (exclude fin base co rw st nt su sv limit (ringA h) (lo h) (hi g.1 base su sv)
      (memU h) (memV h) split force).elim

end LiftAA
end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem tangentAA (w : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 1 ∧ Transcendental ℂ (W h) ∧
      CurvatureTwo h ∧ EndsW1o h ∧
      (∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (Third.k h)⁻¹ 0 → LiftAA.Bounded h r O) ∧
      ∃ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) ∧ Reduces O (Third.k h)⁻¹ 0 ∧ LiftAA.Bounded h r O := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,tw,cur,prev,tng,O,base,st,a⟩ := tangentZ w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,tw,cur,prev,
    fun A b c => LiftAA.bound r rows tw cur b c (tng A b c),
    O,base,st,LiftAA.bound r rows tw cur base st a⟩

end QSR.Integration
