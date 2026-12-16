import Witness185
import FinalFastTe
import Final0ao
import OrbitGt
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
open FastGe FastTc Spectrum0x HarmonicGt

theorem Data179.additional (d : Data179 h p r) (O : ValuationSubring K)
    (co : ConstantsIn O) (ik : Third.k h∈O) : P h∈O ∧ δ (mass h)∈O := by
  obtain ⟨_,e⟩ := d.system.exists
  obtain ⟨_,ip,_,iu⟩ := d.regular co ik
  exact ⟨ip,Finite0an.mass_regular r d.rows e.closed d.rank.le co ik ip iu⟩

theorem Data179.motion (d : Data179 h p r) {N κ β η : ℝ} (nn : N≠0) (nk : κ≠0)
    (pol : ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → PairTe h O N (κ*m.a^2) β η) :
    ∃ T J x s, Orbit h N κ β η T J x s := by
  obtain ⟨γ,θ,g,v⟩ := constantTe d.additional pol
  suffices i : HarmonicGt.Input h N κ β γ η θ from i.orbit
  refine ⟨d.tk,nk,nn,?_,g,v⟩
  intro O co ik
  obtain ⟨_,e⟩ := d.system.exists
  obtain ⟨_,ip,_,iu⟩ := d.regular co ik
  exact ⟨ip,Finite0ao.regular r d.rows e.closed d.rank.le co ik ip iu g v
    (mul_ne_zero nk (pow_ne_zero _ m.a_ne))⟩

def Unit186 (h : Ready u m) (r : Remaining) : Prop :=
  OneTc m r ∧ ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → ∃ w t, FreeTb h r O w t

def Split186 (h : Ready u m) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r) ∨ (Rapid183 h r ∧
    (Unit186 h r ∨
    (TwoLabels m r ∧ ∃ β η U V T J x s, dataTwo m r β η U V ∧ Orbit h (2/3) (-9) β η T J x s) ∨
    (SevenLabels m r ∧ ∃ β η U V T J x s, dataSeven m r β η U V ∧ Orbit h (7/16) (128/625) β η T J x s)))

theorem witness186 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Split186 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,a⟩ := witness185 w
  refine ⟨Ω,B,p,ψ,u,m,r,h,d,z,?_⟩
  rcases a with g|⟨l,f⟩
  · exact .inl g
  refine .inr ⟨l,?_⟩
  rcases f with g|⟨b,y⟩|⟨b,y⟩
  · exact .inl g
  · obtain ⟨β,η,U,V,c⟩ := chooseTwo m r
    have po (O : ValuationSubring K) (co : ConstantsIn O) (ik : Third.k h∉O) :=
      let ⟨_,_,_,s⟩ := y O co ik
      twoPair s d.rows c
    obtain ⟨T,J,x,s,e⟩ := d.motion (by norm_num) (by norm_num) po
    exact .inr (.inl ⟨b,β,η,U,V,T,J,x,s,c,e⟩)
  obtain ⟨β,η,U,V,c⟩ := chooseSeven m r
  have po (O : ValuationSubring K) (co : ConstantsIn O) (ik : Third.k h∉O) :=
    let ⟨_,_,_,s⟩ := y O co ik
    sevenPair s d.rows c
  obtain ⟨T,J,x,s,e⟩ := d.motion (by norm_num) (by norm_num) po
  exact .inr (.inr ⟨b,β,η,U,V,T,J,x,s,c,e⟩)

end QSR.Integration
