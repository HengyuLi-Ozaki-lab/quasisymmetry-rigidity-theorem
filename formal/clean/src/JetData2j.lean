import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 95000000
set_option maxRecDepth 110000
attribute [local instance] czW1f

noncomputable def v2j {F : Type} [CommRing F] (p : F) := -2*(p+1)*(p+2)
noncomputable def q2j {F : Type} [CommRing F] (p x : F) := v2j p+x
noncomputable def dq2j {F : Type} [CommRing F] (p x dx : F) := (-4*p-6)*q2j p x+dx
noncomputable def n2j {F : Type} [CommRing F] (p y : F) := 2*(p+2)+y
noncomputable def f2j {F : Type} [CommRing F] (p x : F) := q2j p x+2*p^2
noncomputable def j2j {F : Type} [CommRing F] (p x dx : F) :=
  dq2j p x dx+7*p*q2j p x+6*p^3
noncomputable def d2j {F : Type} [CommRing F] (p y : F) := p+4+y
noncomputable def g2j {F : Type} [CommRing F] (p x y dy : F) :=
  q2j p x+dy+n2j p y*d2j p y
noncomputable def i2j {F : Type} [CommRing F] (p x y dx dy ddy : F) :=
  dq2j p x dx+ddy+(2*q2j p x+dy)*d2j p y+n2j p y*(q2j p x+dy)+
    (p+n2j p y)*g2j p x y dy

end QSR.Integration.Ord.AxisField.Lower
