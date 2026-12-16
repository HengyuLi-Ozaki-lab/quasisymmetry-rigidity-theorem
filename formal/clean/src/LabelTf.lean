import BezoutTf
import FinalTc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTf
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe FastTc Bound0y
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}
variable {r : Remaining}

theorem offset (m : Mark Ω B Ψ) (r : Remaining) :
    tbB m r=Bound0y.tag m r-4*diff m r := by unfold tbB Bound0y.tag diff; ring

theorem expansion (z : r.p₂ 1=0) (m : Mark Ω B Ψ) :
    CommonTD.H2 m r= -8*(tcF m r+Label0z.M m r)+3*(tbB m r)^2-
      3*(Bound0y.tag m r+8)*tbB m r+3*(Bound0y.tag m r)^2/2+16*Bound0y.tag m r-40 := by
  rw [CommonTD.labels,z]
  unfold tcF tbB
  ring

theorem notOne (c : CommonTK.Labels m r) (z : r.p₂ 1=0) (g : OneTc m r) : False := by
  have d : diff m r=2+6*tcE m r := by unfold tcE;ring
  have p := g.1.2
  rw [offset,d] at p
  have q := expansion z m
  rw [g.2.2.1,g.2.2.2,offset,d] at q
  exact one_false (E:=tcE m r) c (by linear_combination p) (by linear_combination -q)

theorem notTwo (c : CommonTK.Labels m r) (z : r.p₂ 1=0) (g : TwoLabels m r) : False := by
  have q := expansion z m
  rw [g.2.2.1,g.2.2.2,offset,g.1] at q
  rcases c with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at q <;> norm_num at q

theorem seven (z : r.p₂ 1=0) (g : SevenLabels m r) :
    CommonTD.H2 m r=2461239*(m.b*m.lam)/229432+3*(Bound0y.tag m r)^2/2-
      4096957*Bound0y.tag m r/573580+326290829/58791950 := by
  have q := expansion z m
  have g' := g.2.2.2
  rw [g.2.2.1,offset,g.1] at q
  rw [offset,g.1] at g'
  linear_combination q-8*g'/120405913600

theorem slow (c : CommonTK.Labels m r) (g : Static0z.Static m r) :
    diff m r=1 ∧ CommonTD.H2 m r=8*(m.b*m.lam)+3*(Bound0y.tag m r)^2/2-8*Bound0y.tag m r+8 := by
  have q := expansion g.1 m
  unfold tcF at q
  rcases g.2.2 with ⟨d,f,j⟩|⟨d,f,j⟩
  · rw [f,j,offset,d] at q
    exact ⟨d,by linear_combination q⟩
  rw [f,j,offset,d] at q
  have o : CommonTD.H2 m r=3*(Bound0y.tag m r)^2/2-8*Bound0y.tag m r+8 := by linear_combination q
  rcases c with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at o <;> norm_num at o

end QSR.Integration.Ord.AxisField.Lower.FastTf
