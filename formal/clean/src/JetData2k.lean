import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 95000000
set_option maxRecDepth 110000
attribute [local instance] czW1f

noncomputable def v2k {F : Type} [CommRing F] (p : F) := -p*(p+2)
noncomputable def q2k {F : Type} [CommRing F] (p x : F) := v2k p+x
noncomputable def dq2k {F : Type} [CommRing F] (p x dx : F) := (-2*p-2)*q2k p x+dx
noncomputable def n2k {F : Type} [CommRing F] (p y : F) := p+2+y
noncomputable def f2k {F : Type} [CommRing F] (p x : F) := q2k p x+2*p^2
noncomputable def j2k {F : Type} [CommRing F] (p x dx : F) :=
  dq2k p x dx+7*p*q2k p x+6*p^3
noncomputable def d2k {F : Type} [CommRing F] (p y : F) := 2+y
noncomputable def g2k {F : Type} [CommRing F] (p x y dy : F) :=
  dy+n2k p y*d2k p y
noncomputable def i2k {F : Type} [CommRing F] (p x y dx dy ddy : F) :=
  ddy+(q2k p x+dy)*d2k p y+n2k p y*dy+
    (p+n2k p y)*g2k p x y dy

end QSR.Integration.Ord.AxisField.Lower
