import BundleW0h
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessFree0h (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      Transcendental ℂ (Third.k h) := by
  obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,per,d,pole,obs⟩ := witnessCubic0g w
  refine ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,per,d,pole,fun alg => ?_⟩
  obtain ⟨tr,cb,_⟩ := obs alg
  exact noCubic0h h r rows tr cb

end QSR.Integration
