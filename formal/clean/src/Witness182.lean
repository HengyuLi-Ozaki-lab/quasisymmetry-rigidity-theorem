import Witness181
import HalfSz
import ObtainSx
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

open LiveSx

def Rapid182 (h : Ready u m) : Prop :=
  AllTangent173 h ∧ ∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ torque h∉O

def Half182 (h : Ready u m) (p : Scalar) : Prop :=
  BoundedGn.Slow h ∧ ∃ (q : Remaining) (C : ℝ),
    m.Sections u p q ∧ FieldRows h q ∧ Measured m q ∧
    Spectrum0x.P h=realInclusion C ∧ q.p₂ 1=0 ∧ Bound0y.diff m q=1 ∧
    X h=W h/2 ∧ Nonempty (Rings m q C)

theorem Data179.finite (d : Data179 h p r) : BoundedGn.Finite h := by
  intro O co ik
  obtain ⟨_,ip,_,id⟩ := d.regular co ik
  exact ⟨ip,id⟩

theorem Data179.slow (d : Data179 h p r) (sl : BoundedGn.Slow h) : Half182 h p := by
  obtain ⟨q,sec,rows,meas⟩ := obtain_rows h d.domain d.eq d.qs
  obtain ⟨P,e⟩ := d.system.exists
  have lim := Time0u.limits q rows d.rank.le e.closed d.ends
  have spec := Spectrum0x.spectrum rows d.ends (Fast0w.modes q rows lim)
  have bounded := Bound0y.consequences rows d.ends spec.1
  have ord := (regular_marks h d.domain d.eq d.qs).1
  obtain ⟨C,hC,z,j,hx,ht⟩ := BoundedGn.half spec bounded d.tk d.ty ord d.finite sl
  obtain ⟨J,co,out⟩ := place_over_field ℂ d.tk
  obtain ⟨w,base,_⟩ := (lim J co out (sl J co out).1).2
  exact ⟨sl,q,C,sec,rows,meas,hC,z,j,hx,EndRead.rings q base hC hx ht⟩

theorem Data179.tangent (d : Data179 h p r) (a : AllTangent173 h) : Rapid182 h ∨ Half182 h p := by
  by_cases v : ∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ torque h∉O
  · exact .inl ⟨a,v⟩
  exact .inr (d.slow (fun O co out => ⟨a O co out,Classical.byContradiction
    fun it => v ⟨O,co,out,it⟩⟩))

def Split182 (h : Ready u m) (p : Scalar) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r) ∨ Rapid182 h ∨ Half182 h p

theorem witness182 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ Split182 h p r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness181 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,q.imp_right d.tangent⟩

end QSR.Integration
