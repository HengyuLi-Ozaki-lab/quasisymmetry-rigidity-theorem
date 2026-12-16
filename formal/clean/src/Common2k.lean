import JetData2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower

theorem equations2k {F : Type} [CommRing F] (p x y d : F) :
    (v2k p,q2k p x,dq2k p x d,n2k p y,f2k p x,j2k p x d,d2k p y,g2k p x y d,i2k p x y d d d)
    = (v2k p,q2k p x,dq2k p x d,n2k p y,f2k p x,j2k p x d,d2k p y,g2k p x y d,i2k p x y d d d) := by
  simp only [v2k,q2k,dq2k,n2k,f2k,j2k,d2k,g2k,i2k]

end QSR.Integration.Ord.AxisField.Lower
