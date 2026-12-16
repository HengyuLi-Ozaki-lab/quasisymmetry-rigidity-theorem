import Witness192
import Final0az
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 42000000
set_option maxRecDepth 80000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {m : Mark Ω B ψ}
variable {h : Ready u m} {r : Remaining}
open FastGe Spectrum0x


def Slow193 (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  torque h∈O ∧ Static0z.Static m r ∧ Bound0y.diff m r=1

def Quick193 (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  torque h∉O ∧ FastTc.SevenLabels m r ∧ ∃ w x t, FastTc.Seven h r O w x t

def Mixed193 (h : Ready u m) (r : Remaining) : Prop :=
  Plain191 m r ∧ ∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ W h∈O ∧ X h∈O ∧
    (Slow193 h r O ∨ Quick193 h r O)

def Cases193 (h : Ready u m) (r : Remaining) : Prop :=
  Common178 h r ∧ CommonTK.Labels m r ∧ (Bound0y.tag m r= -169/2 ∨ Mixed193 h r)

theorem Data179.cut193 (d : Data179 h p r) (q : Bundle191 h r) : Cases193 h r := by
  obtain ⟨e,l,q⟩ := q
  refine ⟨e,l,?_⟩
  rcases q with ⟨a,_⟩|⟨p,O,co,out,iw,t⟩
  · exact .inl a
  rcases t with s|⟨ix,g⟩|⟨ix,g⟩
  · obtain ⟨R,cr,ik,jw,jx⟩ := e.1
    exact .inl (Series0ax.mixedPoles r d.rows d.ends co s cr ik jw jx).1
  · exact .inr ⟨p,O,co,out,iw,ix,.inl g⟩
  exact .inr ⟨p,O,co,out,iw,ix,.inr g⟩

theorem witness193 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Cases193 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,q⟩ := witness192 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,z,d.cut193 q⟩
end QSR.Integration
