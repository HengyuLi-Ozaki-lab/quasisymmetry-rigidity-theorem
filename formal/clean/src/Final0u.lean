import End0u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0u
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack FaceZ Time0t Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 360000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {x y w : ResidueField O}

def Limits (h : Ready u m) (r : Remaining) : Prop :=
  ∀ (O : ValuationSubring K) (co : ConstantsIn O), k h∉O → X h∈O →
    torque h/k h∈O ∧ ∃ w, Base h O co w ∧
      (torque h∉O → Reduces O (torque h/k h) 0 → Slow h r O w)

theorem limits (r : Remaining) (rows : FieldRows h r)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (closed : intrinsic h = L h 3) (ends : EndsW0j h) : Limits h r := by
  intro O co out mx
  obtain ⟨w,d⟩ := setup co rank closed ends out mx
  exact ⟨d.limit r rows,w,d,d.slow r rows⟩

end QSR.Integration.Ord.AxisField.Lower.Time0u

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
attribute [local instance] czW1f

theorem witness_limits0u (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
      Transcendental ℂ (mass h) ∧ Time0t.Barrier h r ∧ Time0u.Limits h r ∧
      PoleDataW0 h ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧
      ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
        GainsN1s h O ∧ EndpointW0r h r O := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,per,rank,ends,ty,b,old⟩ := witness_fiber0t w
  obtain ⟨P,ex⟩ := per.exists
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,per,rank,ends,ty,b,
    Time0u.limits r rows rank.le ex.closed ends,old⟩
end QSR.Integration
