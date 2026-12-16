import Proof0aa
import Final0z
import FinalTA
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





open Time0s
theorem force_eq (r : Remaining) :
    forceW0m m r =
    9*m.a^3*(8*Label0z.D m r+(10*m.b*r.p₂ 2/m.a-8*r.p₂ 0-12-m.b*m.lam)*r.p₂ 1) := by
  unfold forceW0m gForceW0m Label0z.D
  have na := m.a_ne
  field_simp
  ring

theorem vanish (r : Remaining) (p : r.p₂ 1=0) (d : Label0z.D m r=0) :
    forceW0m m r=0 := by
  rw [force_eq,p,d]
  ring

theorem strong_zero (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (se : StrongEnd h O) :
    forceW0m m r=0 := by
  exact vanish r (physical_end r rows ends co se.1 se.2.1 se.2.2).2.1.1.1
    (Strong0aa.strong rows ends co se).1

theorem tangent_zero (r : Remaining) (st : Static0z.Static m r) :
    forceW0m m r=0 := vanish r st.1 st.2.1

theorem xi (r : Remaining) :
    realCoefficientW0l m r=Bound0y.tag m r+4 := by
  unfold realCoefficientW0l Bound0y.tag
  have na := m.a_ne
  field_simp
  ring

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
