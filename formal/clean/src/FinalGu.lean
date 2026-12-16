import FinishGu
import Final0aq
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT
open HarmonicGt FastGe Bound0y
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 94000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining}


variable {β η T J Uc Vc : ℝ} {x s : K}

theorem excludeTwo (rows : FieldRows h r) (hq : r.p₂ 1=0)
    (i : HarmonicGt.Orbit h (2/3) (-9) β η T J x s)
    (hd : diff m r= -2)
    (uc : Uc= -(91*tbB m r+28*(m.b*m.lam)-356)/504)
    (vc : Vc= -(35*tbB m r+28*(m.b*m.lam)-76)/112)
    (bp : β*(m.b/m.a)= -2*(2*Uc/(2/3-2)-m.b*m.lam-4*(2/3)*(-1)/(2/3-2)^2-2*Vc)/(1-2/3))
    (et : η=(2/3)/2+(2/3-2)*Uc/(2*(-1))) : False := by
  have e := simple i rows hq
  rw [hd] at e
  exact closeTwo (tbB m r) (m.b*m.lam) T J (m.b*r.K₀) Uc Vc i.tpos i.jpos uc vc
    (i.be.symm.trans bp) (i.mu.symm.trans et) e.1 e.2.1 e.2.2

theorem excludeSeven (rows : FieldRows h r) (hq : r.p₂ 1=0)
    (i : HarmonicGt.Orbit h (7/16) (128/625) β η T J x s)
    (hd : diff m r= 59/64)
    (uc : Uc= -(1027091*tbB m r-147600*(m.b*m.lam)+1737884)/58791950)
    (vc : Vc= (2606288*tbB m r-8141575*(m.b*m.lam)-3386464)/58791950)
    (bp : β*(m.b/m.a)= -2*(2*Uc/(7/16-2)-m.b*m.lam-4*(7/16)*(1/32)/(7/16-2)^2-2*Vc)/(1-7/16))
    (et : η=(7/16)/2+(7/16-2)*Uc/(2*(1/32))) : False := by
  have e := simple i rows hq
  rw [hd] at e
  exact closeSeven (tbB m r) (m.b*m.lam) T J (m.b*r.K₀) Uc Vc i.tpos i.jpos uc vc
    (i.be.symm.trans bp) (i.mu.symm.trans et) e.1 e.2.1 e.2.2

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
