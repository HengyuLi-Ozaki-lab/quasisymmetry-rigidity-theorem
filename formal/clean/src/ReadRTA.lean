import RawTA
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
namespace CommonTA
open FaceZ





noncomputable def topR {F : Type} [Field F] (a b l p r k v w x d e t f j : F) := ((((((((((((((((((((((((a*b)*(k^2))*l)*(w^2))+(((16*a)*(d^2))*(v^2)))+(((4*a)*d)*(k^2)))-((((8*a)*d)*(v^2))*(w^2)))+(((((72*a)*d)*(v^2))*w)*x))-((((32*a)*d)*(v^2))*(x^2)))-((((16*a)*e)*(v^2))*w))+((((16*a)*e)*(v^2))*x))+((16*a)*(f^2)))+((((40*a)*f)*t)*w))-((((32*a)*f)*t)*x))+(((16*a)*j)*t))-((((4*a)*(k^2))*p)*(w^2)))-(((4*a)*(k^2))*(w^2)))+((((12*a)*(k^2))*w)*x))-(((8*a)*(t^2))*(w^2)))+((((8*a)*(t^2))*w)*x))+((((64*a)*(v^2))*(w^3))*x))-((((56*a)*(v^2))*(w^2))*(x^2)))+((((8*a)*(v^2))*w)*(x^3)))+((((2*b)*(k^2))*r)*(w^2)))

theorem readR (h : Ready u m) (r : Remaining) (η v γ : K) (eq : γ=η*v) :
    η^2*γ^2*readW0q h r codeR=topR (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) (γ*k h) (v) (η*W h) (η*X h) (η^2*δ (X h)) (η^3*δ (δ (X h))) (γ*torque h) (γ*η^1*δ (torque h)) (γ*η^2*δ (δ (torque h))) := by
  have z : readW0q h r codeR=(((((((((((((((((((((((((realInclusion m.a)*(realInclusion m.b))*((k h)^2))*(realInclusion m.lam))*((W h)^2))+((((16:ℕ):K)*(realInclusion m.a))*((δ (X h))^2)))+(((((4:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((k h)^2)))-(((((8:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((W h)^2)))+((((((72:ℕ):K)*(realInclusion m.a))*(δ (X h)))*(W h))*(X h)))-(((((32:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((X h)^2)))-(((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (X h))))*(W h)))+(((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (X h))))*(X h)))+((((16:ℕ):K)*(realInclusion m.a))*((δ (torque h))^2)))+((((((40:ℕ):K)*(realInclusion m.a))*(δ (torque h)))*(torque h))*(W h)))-((((((32:ℕ):K)*(realInclusion m.a))*(δ (torque h)))*(torque h))*(X h)))+(((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (torque h))))*(torque h)))-((((((4:ℕ):K)*(realInclusion m.a))*((k h)^2))*(realInclusion (r.p₂ 0)))*((W h)^2)))-(((((4:ℕ):K)*(realInclusion m.a))*((k h)^2))*((W h)^2)))+((((((12:ℕ):K)*(realInclusion m.a))*((k h)^2))*(W h))*(X h)))-(((((8:ℕ):K)*(realInclusion m.a))*((torque h)^2))*((W h)^2)))+((((((8:ℕ):K)*(realInclusion m.a))*((torque h)^2))*(W h))*(X h)))+(((((64:ℕ):K)*(realInclusion m.a))*((W h)^3))*(X h)))-(((((56:ℕ):K)*(realInclusion m.a))*((W h)^2))*((X h)^2)))+(((((8:ℕ):K)*(realInclusion m.a))*(W h))*((X h)^3)))+((((((2:ℕ):K)*(realInclusion m.b))*((k h)^2))*(realInclusion (r.p₂ 2)))*((W h)^2))) := rfl
  rw [z,eq]
  simp only [topR,Nat.cast_ofNat]
  ring

theorem redR (r : Remaining) (co : ConstantsIn O)
    {η v γ : K} (eq : γ=η*v) {u₀ v₀ w x d e t f j : ResidueField O}
    (rk : Reduces O (γ*k h) u₀)
    (rv : Reduces O (v) v₀)
    (rw : Reduces O (η*W h) w)
    (rx : Reduces O (η*X h) x)
    (rd : Reduces O (η^2*δ (X h)) d)
    (re : Reduces O (η^3*δ (δ (X h))) e)
    (rt : Reduces O (γ*torque h) t)
    (rf : Reduces O (γ*η^1*δ (torque h)) f)
    (rj : Reduces O (γ*η^2*δ (δ (torque h))) j) :
    Reduces O (η^2*γ^2*readW0q h r codeR) (topR (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 2:ℂ)) u₀ v₀ w x d e t f j) := by
  rw [readR h r η v γ eq]
  have f := (((((((((((((((((((((((((co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))).mul (rk.pow 2)).mul (co.specialize (m.lam:ℂ))).mul (rw.pow 2)).add ((((num O 16).mul (co.specialize (m.a:ℂ))).mul (rd.pow 2)).mul (rv.pow 2))).add ((((num O 4).mul (co.specialize (m.a:ℂ))).mul rd).mul (rk.pow 2))).sub (((((num O 8).mul (co.specialize (m.a:ℂ))).mul rd).mul (rv.pow 2)).mul (rw.pow 2))).add ((((((num O 72).mul (co.specialize (m.a:ℂ))).mul rd).mul (rv.pow 2)).mul rw).mul rx)).sub (((((num O 32).mul (co.specialize (m.a:ℂ))).mul rd).mul (rv.pow 2)).mul (rx.pow 2))).sub (((((num O 16).mul (co.specialize (m.a:ℂ))).mul re).mul (rv.pow 2)).mul rw)).add (((((num O 16).mul (co.specialize (m.a:ℂ))).mul re).mul (rv.pow 2)).mul rx)).add (((num O 16).mul (co.specialize (m.a:ℂ))).mul (rf.pow 2))).add (((((num O 40).mul (co.specialize (m.a:ℂ))).mul rf).mul rt).mul rw)).sub (((((num O 32).mul (co.specialize (m.a:ℂ))).mul rf).mul rt).mul rx)).add ((((num O 16).mul (co.specialize (m.a:ℂ))).mul rj).mul rt)).sub (((((num O 4).mul (co.specialize (m.a:ℂ))).mul (rk.pow 2)).mul (co.specialize (r.p₂ 0:ℂ))).mul (rw.pow 2))).sub ((((num O 4).mul (co.specialize (m.a:ℂ))).mul (rk.pow 2)).mul (rw.pow 2))).add (((((num O 12).mul (co.specialize (m.a:ℂ))).mul (rk.pow 2)).mul rw).mul rx)).sub ((((num O 8).mul (co.specialize (m.a:ℂ))).mul (rt.pow 2)).mul (rw.pow 2))).add (((((num O 8).mul (co.specialize (m.a:ℂ))).mul (rt.pow 2)).mul rw).mul rx)).add (((((num O 64).mul (co.specialize (m.a:ℂ))).mul (rv.pow 2)).mul (rw.pow 3)).mul rx)).sub (((((num O 56).mul (co.specialize (m.a:ℂ))).mul (rv.pow 2)).mul (rw.pow 2)).mul (rx.pow 2))).add (((((num O 8).mul (co.specialize (m.a:ℂ))).mul (rv.pow 2)).mul rw).mul (rx.pow 3))).add (((((num O 2).mul (co.specialize (m.b:ℂ))).mul (rk.pow 2)).mul (co.specialize (r.p₂ 2:ℂ))).mul (rw.pow 2)))
  simp only [Nat.cast_ofNat] at f
  exact f

end CommonTA
end QSR.Integration.Ord.AxisField.Lower
