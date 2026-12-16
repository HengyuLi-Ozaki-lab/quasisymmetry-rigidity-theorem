import Result0y
import Conflict0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

def Consequences (h : Ready u m) (r : Remaining) : Prop :=
  ∀ (O : ValuationSubring K) (co : ConstantsIn O), k h∉O → X h∈O → torque h∈O →
    Result h r O co ∧
      (∀ S : ValuationSubring K, ConstantsIn S → StrongEnd h S →
        (tag m r=2 ∨ tag m r= -10) ∧
        ∀ (J : ValuationSubring K), ConstantsIn J → mass h∉J → k h∈J → Reduces J (k h) 0)

theorem consequences (rows : FieldRows h r) (ends : EndsW0j h) (td : Tangent h r) :
    Consequences h r := by
  intro O co out ix it
  have res := result rows td co out ix it
  refine ⟨res,?_⟩
  intro S cs se
  have pr := (physical_end r rows ends cs se.1 se.2.1 se.2.2).2.1.1
  have eq := strong_tag pr
  constructor
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,ed,_⟩|⟨_,ed,_⟩⟩ := res
    · exact .inl (by linarith only [ed,eq])
    · exact .inr (by linarith only [ed,eq])
  · intro J cj yp ik
    obtain ⟨κ,rk⟩ : ∃ κ, Reduces J (k h) κ := ⟨_,Reduces.self (⟨_,ik⟩:J)⟩
    have nz : κ=0 := by
      by_contra nk
      exact unit_conflict rows ends td co out ix it cs se cj yp rk nk
    exact nz ▸ rk

end QSR.Integration.Ord.AxisField.Lower.Bound0y

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
attribute [local instance] czW1f

theorem witness_bounded0y (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
      Transcendental ℂ (mass h) ∧ Time0t.Barrier h r ∧ Time0u.Limits h r ∧ Fast0w.Modes h r ∧ Spectrum0x.Spectrum h r ∧ Bound0y.Consequences h r ∧
      PoleDataW0 h ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧
      ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
        GainsN1s h O ∧ EndpointW0r h r O := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,per,rank,ends,ty,b,l,ms,sp,old⟩ := witness_spectrum0x w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,per,rank,ends,ty,b,l,ms,sp,
    Bound0y.consequences rows ends sp.1,old⟩
end QSR.Integration
