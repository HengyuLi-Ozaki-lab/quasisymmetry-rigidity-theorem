import JetData2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower

theorem equations2j {F : Type} [CommRing F] (p x y d : F) :
    (v2j p,q2j p x,dq2j p x d,n2j p y,f2j p x,j2j p x d,d2j p y,g2j p x y d,i2j p x y d d d)
    = (v2j p,q2j p x,dq2j p x d,n2j p y,f2j p x,j2j p x d,d2j p y,g2j p x y d,i2j p x y d d d) := by
  simp only [v2j,q2j,dq2j,n2j,f2j,j2j,d2j,g2j,i2j]

end QSR.Integration.Ord.AxisField.Lower
