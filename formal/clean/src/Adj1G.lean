import Primitive1G
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

theorem jetAdj (co : ConstantsIn O) {c l d n w t f : K}
    {C L D N W T A H : ResidueField O}
    (pc : Lift h O 1 c 0 C 0) (pl : Lift h O 1 l 0 L 0)
    (pd : Lift h O 1 d 0 D 0) (pn : Lift h O 1 n 0 N 0)
    (pw : Lift h O 1 w (-(w^2+c)) W A)
    (pt : Lift h O 1 t f T 0) (pf : Lift h O 1 f (w*f) 0 H) :
    Lift h O 1 (pJ c l d 0 n w t f) (dJ c l d 0 w t f) (pJ C L D 0 N W T 0)
      (-2*C*W*T^2*A+(-8*C*T+12*C*L-7*D)*W*H) := by
  have y := (((pc.mul ((((((Lift.lit h co 1 2).mul pc).sub (pw.sq)).mul (pt.sq)).sub ((((Lift.lit h co 1 8).mul pw).mul pf).mul pt)).add ((((((Lift.lit h co 1 4).neg).mul pc).mul pl).add ((Lift.lit h co 1 2).mul pd)).mul pt))).add ((((((Lift.lit h co 1 12).mul pc).mul pl).sub ((Lift.lit h co 1 7).mul pd)).mul pf).mul pw)).add (pc.mul pn))
  unfold pJ dJ
  convert y using 1 <;> ring

theorem jetG (co : ConstantsIn O) {c l d n w t f y dy : K}
    {C L D N W T A H R : ResidueField O}
    (pc : Lift h O 1 c 0 C 0) (pl : Lift h O 1 l 0 L 0)
    (pd : Lift h O 1 d 0 D 0) (pn : Lift h O 1 n 0 N 0)
    (pw : Lift h O 1 w (-(w^2+c)) W A)
    (pt : Lift h O 1 t f T 0) (pf : Lift h O 1 f (w*f) 0 H)
    (py : Lift h O 1 y dy (-T^2*W) R) :
    Lift h O 1 (c*w*y-pJ c l d 0 n w t f)
      (c*w*dy+c*y*(-(w^2+c))-dJ c l d 0 w t f)
      (C*W*(-T^2*W)-pJ C L D 0 N W T 0)
      (C*A*(-T^2*W)+C*W*R-(-2*C*W*T^2*A+(-8*C*T+12*C*L-7*D)*W*H)) := by
  have b := jetAdj co pc pl pd pn pw pt pf
  convert ((pc.mul pw).mul py).sub b using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
