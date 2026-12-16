import RawTB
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
namespace CommonTB
open FaceZ





noncomputable def evalR {F : Type} [Field F] (a b l p r s2 s1 s3 w x d e t f j : F) := (((((((((((((((((((16*a)*(d^2))-(((8*a)*d)*(w^2)))+((((72*a)*d)*w)*x))-(((32*a)*d)*(x^2)))-(((16*a)*e)*w))+(((16*a)*e)*x))+((16*a)*(f^2)))+((((40*a)*f)*t)*w))-((((32*a)*f)*t)*x))+(((16*a)*j)*t))-(((8*a)*(t^2))*(w^2)))+((((8*a)*(t^2))*w)*x))+(((64*a)*(w^3))*x))-(((56*a)*(w^2))*(x^2)))+(((8*a)*w)*(x^3)))+(s1*(((((((((-20)*a)*f)*l)*w)+((((16*a)*f)*l)*x))-(((8*a)*j)*l))+((((8*a)*l)*t)*(w^2)))-(((((8*a)*l)*t)*w)*x))))+(s2*((((((((a*b)*l)*(w^2))+((4*a)*d))-(((4*a)*p)*(w^2)))-((4*a)*(w^2)))+(((12*a)*w)*x))+(((2*b)*r)*(w^2)))))+(s3*((((((((((40*(a^2))*d)*t)+(((16*(a^2))*f)*w))-(((72*(a^2))*f)*x))+((16*(a^2))*j))-((24*(a^2))*(t^3)))+(((16*(a^2))*t)*(w^2)))+((((128*(a^2))*t)*w)*x))-(((24*(a^2))*t)*(x^2)))))

theorem readR (h : Ready u m) (r : Remaining) (η : K) :
    η^4*readW0q h r codeR=evalR (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) ((η*k h)^2) (η) (η*(k h)⁻¹^2) (η*W h) (η*X h) (η^2*δ (X h)) (η^3*δ (δ (X h))) (η*torque h) (η^2*δ (torque h)) (η^3*δ (δ (torque h))) := by
  have z : readW0q h r codeR=(((((((((((((((((((((16:ℕ):K)*(realInclusion m.a))*((δ (X h))^2))-(((((8:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((W h)^2)))+((((((72:ℕ):K)*(realInclusion m.a))*(δ (X h)))*(W h))*(X h)))-(((((32:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((X h)^2)))-(((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (X h))))*(W h)))+(((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (X h))))*(X h)))+((((16:ℕ):K)*(realInclusion m.a))*((δ (torque h))^2)))+((((((40:ℕ):K)*(realInclusion m.a))*(δ (torque h)))*(torque h))*(W h)))-((((((32:ℕ):K)*(realInclusion m.a))*(δ (torque h)))*(torque h))*(X h)))+(((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (torque h))))*(torque h)))-(((((8:ℕ):K)*(realInclusion m.a))*((torque h)^2))*((W h)^2)))+((((((8:ℕ):K)*(realInclusion m.a))*((torque h)^2))*(W h))*(X h)))+(((((64:ℕ):K)*(realInclusion m.a))*((W h)^3))*(X h)))-(((((56:ℕ):K)*(realInclusion m.a))*((W h)^2))*((X h)^2)))+(((((8:ℕ):K)*(realInclusion m.a))*(W h))*((X h)^3)))+((((1:ℕ):K))*(((((((((-((20:ℕ):K))*(realInclusion m.a))*(δ (torque h)))*(realInclusion m.lam))*(W h))+((((((16:ℕ):K)*(realInclusion m.a))*(δ (torque h)))*(realInclusion m.lam))*(X h)))-(((((8:ℕ):K)*(realInclusion m.a))*(δ (δ (torque h))))*(realInclusion m.lam)))+((((((8:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*(torque h))*((W h)^2)))-(((((((8:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*(torque h))*(W h))*(X h)))))+((k h^2)*(((((((((realInclusion m.a)*(realInclusion m.b))*(realInclusion m.lam))*((W h)^2))+((((4:ℕ):K)*(realInclusion m.a))*(δ (X h))))-(((((4:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 0)))*((W h)^2)))-((((4:ℕ):K)*(realInclusion m.a))*((W h)^2)))+(((((12:ℕ):K)*(realInclusion m.a))*(W h))*(X h)))+(((((2:ℕ):K)*(realInclusion m.b))*(realInclusion (r.p₂ 2)))*((W h)^2)))))+(((k h)⁻¹^2)*((((((((((((40:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*(torque h))+(((((16:ℕ):K)*((realInclusion m.a)^2))*(δ (torque h)))*(W h)))-(((((72:ℕ):K)*((realInclusion m.a)^2))*(δ (torque h)))*(X h)))+((((16:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (torque h)))))-((((24:ℕ):K)*((realInclusion m.a)^2))*((torque h)^3)))+(((((16:ℕ):K)*((realInclusion m.a)^2))*(torque h))*((W h)^2)))+((((((128:ℕ):K)*((realInclusion m.a)^2))*(torque h))*(W h))*(X h)))-(((((24:ℕ):K)*((realInclusion m.a)^2))*(torque h))*((X h)^2))))) := rfl
  rw [z]
  simp only [evalR,Nat.cast_ofNat,Nat.cast_one]
  ring

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
