import JointCases156
import FinalW0r
import WrapT1
import GenericEndT1
import Final2o
import FinalW4k

/-! Fixed A93/A156 interfaces. No replacement of Cases156. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000

open QSR.Integration.Ord.AxisField.Lower.PackT
variable (check : inspectPlan equationsT1 totalT1 rhsT1 = true)
include check

theorem conditional_trace157 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
      ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
        GainsN1s h O ∧ EndpointW0r h r O := by
  obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,per,d,_,_,_,_,ends,_⟩ := witnessFree0m w
  refine ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,.inl ⟨rfl,le_of_eq d⟩,per,d,ends,?_⟩
  intro O co out bad mw
  obtain ⟨_,R,g,t⟩ := (ends O co out).resolve_left (fun p => bad p.1)
  obtain ⟨gains,head⟩ := common_checkedT1 r rows expansionFastT1 check O R ⟨g,mw⟩ (t.resolve_right (fun q => q.1 mw)).2.1
  obtain ⟨v,hv⟩ : ∃ v, Reduces O (W h) v := ⟨_,Reduces.self (⟨_,mw⟩:O)⟩
  exact ⟨gains,endpointW0r h r rows ends co out bad mw gains hv (head co _ hv)⟩

theorem conditional_tangent157 (w : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 1 ∧ Transcendental ℂ (W h) ∧
      CurvatureTwo h ∧ EndsW1o h ∧
      (∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (Third.k h)⁻¹ 0 → TangentT1 h O) ∧
      ∃ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) ∧ Reduces O (Third.k h)⁻¹ 0 ∧ TangentT1 h O := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,_,tw,c⟩ := witness_independentW1f w
  have b := poleW1g h r rows tw c
  have e := endW1i h r rows c b
  have test : TestHW1j h := by
    intro O η R g co C sq bad mL z vz
    exact headHW1j r rows g co sq bad mL vz
  have j := endsW1j r rows test e
  have out := endsW1o r rows tw b (endsW1n r rows j)
  obtain ⟨O,base,_,st,_⟩ := c.2.1
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tw,c,out,
    fun _ => tangentT1 tw c b out (common_checkedT1 r rows expansionFastT1 check),O,base,st,tangentT1 tw c b out (common_checkedT1 r rows expansionFastT1 check) base st⟩

end QSR.Integration
