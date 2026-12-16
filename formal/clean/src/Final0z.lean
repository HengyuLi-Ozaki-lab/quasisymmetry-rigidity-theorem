import Transfer0z
import Final0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Static0z
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 210000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y

theorem static (rows : FieldRows h r) (res : Bound0y.Result h r O co) : Static m r := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨eq,w,x,v,s,_,_,g,rv,_,_,_,_,_,_,d⟩ := res
  have dx := g.base.still _ (x_mem h) (as_member g.rx)
  have dv := g.base.still _ (torsion_mem h) (as_member rv)
  have ddv := g.base.still _ (intrinsic_stable h _ (torsion_mem h)) (as_member dv)
  have hv := (reduceH r co g.base.shear g.rx dx rv dv ddv).unique
    (vanishH r rows g.base (as_member rv))
  have jv := (reduceJ r co g.base.shear g.rx).unique (vanishJ r rows g.base (as_member rv))
  have sq := g.base.sq
  rw [FaceZ.constant,map_mul] at sq
  have ds : (2*x=w ∧ diff m r=1) ∨ (x=w ∧ diff m r=2) := by
    rcases d with ⟨hx,e,_⟩|⟨hx,e,_⟩
    · exact .inr ⟨hx,e⟩
    · exact .inl ⟨hx,e⟩
  exact convert_labels (m:=m) (r:=r) ((putConstant co).comp Complex.ofRealHom)
    g.base.nw sq eq ds hv jv

def Restriction (h : Ready u m) (r : Remaining) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → X h∈O → torque h∈O → Static m r

theorem restriction (rows : FieldRows h r) (bd : Consequences h r) : Restriction h r :=
  fun O co out ix it => static rows (bd O co out ix it).1

end QSR.Integration.Ord.AxisField.Lower.Static0z

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
attribute [local instance] czW1f

theorem witness_static0z (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
      Transcendental ℂ (mass h) ∧ Time0t.Barrier h r ∧ Time0u.Limits h r ∧ Fast0w.Modes h r ∧ Spectrum0x.Spectrum h r ∧ Bound0y.Consequences h r ∧ Static0z.Restriction h r ∧
      PoleDataW0 h ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧
      ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
        GainsN1s h O ∧ EndpointW0r h r O := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,per,rank,ends,ty,b,l,ms,sp,bd,old⟩ := witness_bounded0y w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,per,rank,ends,ty,b,l,ms,sp,bd,
    Static0z.restriction rows bd,old⟩
end QSR.Integration
