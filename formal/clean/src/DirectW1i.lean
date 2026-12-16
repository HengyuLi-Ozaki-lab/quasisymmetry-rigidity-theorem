import CheckW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def directPW1i {L : Type} [Field L] (a c l w p5 p6 p7 p8 k t x d f v p q : L) :=
  ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a^6)*(t^8))-(((2*(a^5))*l)*(t^6)))+(((5*(a^4))*c)*(t^4)))-(((4*(a^4))*d)*(t^4)))+(((a^4)*(l^2))*(t^4)))+(((4*(a^4))*p6)*(t^2)))-(((3*(a^4))*(t^6))*v))+(((6*(a^4))*(t^4))*(w^2)))-((((34*(a^4))*(t^4))*w)*x))+(((60*(a^4))*(t^4))*(x^2)))-((8*(a^4))*(t^2)))-((((a^3)*c)*l)*(t^2)))+((((4*(a^3))*l)*(t^4))*v))-((((8*(a^3))*l)*(t^2))*(w^2)))+(((((16*(a^3))*l)*(t^2))*w)*x))-((((8*(a^3))*l)*(t^2))*(x^2)))+((6*(a^3))*l))-((2*(a^3))*p5))+((((6*(a^3))*p7)*(t^2))*w))-((((12*(a^3))*p7)*(t^2))*x))+((16*(a^2))*(c^2)))+(((32*(a^2))*c)*d))+((((2*(a^2))*c)*(k^2))*p6))-(((4*(a^2))*c)*(k^2)))-(((a^2)*c)*(l^2)))-((((2*(a^2))*c)*p8)*(t^2)))-((((38*(a^2))*c)*(t^2))*v))+(((28*(a^2))*c)*(w^2)))+((((32*(a^2))*c)*w)*x))-(((28*(a^2))*c)*(x^2)))+((16*(a^2))*(d^2)))+(((4*(a^2))*d)*(k^2)))-((((28*(a^2))*d)*(t^2))*v))-(((8*(a^2))*d)*(w^2)))+((((72*(a^2))*d)*w)*x))-(((32*(a^2))*d)*(x^2)))-(((16*(a^2))*f)*w))+(((16*(a^2))*f)*x))-((((4*(a^2))*(k^2))*p6)*(w^2)))-(((4*(a^2))*(k^2))*(w^2)))+((((12*(a^2))*(k^2))*w)*x))-((((a^2)*(l^2))*(t^2))*v))+(((2*(a^2))*(l^2))*(w^2)))-((((2*(a^2))*(l^2))*w)*x))+((((2*(a^2))*p)*(t^2))*w))+((((12*(a^2))*p)*(t^2))*x))-(((8*(a^2))*p6)*v))-(((4*(a^2))*q)*(t^2)))+(((15*(a^2))*(t^4))*(v^2)))-((((12*(a^2))*(t^2))*v)*(w^2)))-(((((80*(a^2))*(t^2))*v)*w)*x))+((((44*(a^2))*(t^2))*v)*(x^2)))+((8*(a^2))*v))+(((64*(a^2))*(w^3))*x))-(((56*(a^2))*(w^2))*(x^2)))+(((8*(a^2))*w)*(x^3)))+(((a*(c^2))*(k^2))*l))+((((a*c)*(k^2))*l)*(w^2)))-(((((6*a)*c)*(k^2))*p7)*w))+((((2*a)*c)*l)*v))-((((2*a)*l)*(t^2))*(v^2)))+((((6*a)*p7)*v)*w))-(((4*(c^2))*(k^2))*p8))+((((2*c)*(k^2))*p8)*(w^2)))+(((4*c)*p8)*v))+(c*(v^2)))+(4*(p^2)))+(((10*p)*v)*w))-(((8*p)*v)*x))+((4*q)*v))+((3*(t^2))*(v^3)))-((2*(v^2))*(w^2)))+(((2*(v^2))*w)*x))
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

theorem exactW1i (r : Remaining) (rows : FieldRows h r) :
    directPW1i (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (V76 h) (δ (V76 h)) (δ (δ (V76 h))) = 0 := by
  obtain ⟨rs,rx,rw',_⟩ := readS74 h r
  have rv : read55 h r symV76 = V76 h := by
    change (k h)^2 * read55 h r s73 = V76 h
    rw [rs];rfl
  have eq := check_equal h r leftP76 exactPW1i checkPW1i
  have van : read55 h r leftP76 = 0 := by
    change 2*(realInclusion m.a)^3*read55 h r originalP59 = 0
    have zero : read55 h r originalP59 = 0 := rowP_zero h r rows
    rw [zero,mul_zero]
  rw [←rv,←rx,←rw']
  exact eq.symm.trans van

end QSR.Integration.Ord.AxisField.Lower