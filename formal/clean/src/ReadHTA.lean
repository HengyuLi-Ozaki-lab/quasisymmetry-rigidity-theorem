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





noncomputable def topH {F : Type} [Field F] (k v w x d e g t f j o : F) := (((((((((((((((((((((((((((((((((((((8*d)*f)*(v^2))*w)-((((8*d)*f)*(v^2))*x))-(((4*d)*j)*(v^2)))+(((2*d)*(k^2))*t))+((((18*d)*t)*(v^2))*(w^2)))-(((((24*d)*t)*(v^2))*w)*x))+((((16*d)*t)*(v^2))*(x^2)))+(((4*e)*f)*(v^2)))-((((10*e)*t)*(v^2))*w))-((8*(f^2))*t))-((f*(k^2))*w))+(((2*f)*(k^2))*x))+(((6*f)*(t^2))*w))+(((16*f)*(t^2))*x))+(((24*f)*(v^2))*(w^3)))-((((46*f)*(v^2))*(w^2))*x))+((((14*f)*(v^2))*w)*(x^2)))+(((4*g)*t)*(v^2)))-(j*(k^2)))-((8*j)*(t^2)))-(((22*j)*(v^2))*(w^2)))+((((26*j)*(v^2))*w)*x))-(((8*j)*(v^2))*(x^2)))+(((6*(k^2))*t)*(w^2)))-((((12*(k^2))*t)*w)*x))+(((8*(k^2))*t)*(x^2)))+(((4*o)*(v^2))*w))-(((4*o)*(v^2))*x))-((6*(t^3))*(w^2)))-(((4*(t^3))*w)*x))+(((56*t)*(v^2))*(w^4)))-((((16*t)*(v^2))*(w^3))*x))+((((18*t)*(v^2))*(w^2))*(x^2)))-((((4*t)*(v^2))*w)*(x^3)))

theorem readH (h : Ready u m) (r : Remaining) (η v γ : K) (eq : γ=η*v) :
    η^2*γ^3*readW0q h r codeH=topH (γ*k h) (v) (η*W h) (η*X h) (η^2*δ (X h)) (η^3*δ (δ (X h))) (η^4*δ (δ (δ (X h)))) (γ*torque h) (γ*η^1*δ (torque h)) (γ*η^2*δ (δ (torque h))) (γ*η^3*δ (δ (δ (torque h)))) := by
  have z : readW0q h r codeH=((((((((((((((((((((((((((((((((((((((8:ℕ):K)*(δ (X h)))*(δ (torque h)))*(W h))-(((((8:ℕ):K)*(δ (X h)))*(δ (torque h)))*(X h)))-((((4:ℕ):K)*(δ (X h)))*(δ (δ (torque h)))))+(((((2:ℕ):K)*(δ (X h)))*((k h)^2))*(torque h)))+(((((18:ℕ):K)*(δ (X h)))*(torque h))*((W h)^2)))-((((((24:ℕ):K)*(δ (X h)))*(torque h))*(W h))*(X h)))+(((((16:ℕ):K)*(δ (X h)))*(torque h))*((X h)^2)))+((((4:ℕ):K)*(δ (δ (X h))))*(δ (torque h))))-(((((10:ℕ):K)*(δ (δ (X h))))*(torque h))*(W h)))-((((8:ℕ):K)*((δ (torque h))^2))*(torque h)))-(((δ (torque h))*((k h)^2))*(W h)))+(((((2:ℕ):K)*(δ (torque h)))*((k h)^2))*(X h)))+(((((6:ℕ):K)*(δ (torque h)))*((torque h)^2))*(W h)))+(((((16:ℕ):K)*(δ (torque h)))*((torque h)^2))*(X h)))+((((24:ℕ):K)*(δ (torque h)))*((W h)^3)))-(((((46:ℕ):K)*(δ (torque h)))*((W h)^2))*(X h)))+(((((14:ℕ):K)*(δ (torque h)))*(W h))*((X h)^2)))+((((4:ℕ):K)*(δ (δ (δ (X h)))))*(torque h)))-((δ (δ (torque h)))*((k h)^2)))-((((8:ℕ):K)*(δ (δ (torque h))))*((torque h)^2)))-((((22:ℕ):K)*(δ (δ (torque h))))*((W h)^2)))+(((((26:ℕ):K)*(δ (δ (torque h))))*(W h))*(X h)))-((((8:ℕ):K)*(δ (δ (torque h))))*((X h)^2)))+(((((6:ℕ):K)*((k h)^2))*(torque h))*((W h)^2)))-((((((12:ℕ):K)*((k h)^2))*(torque h))*(W h))*(X h)))+(((((8:ℕ):K)*((k h)^2))*(torque h))*((X h)^2)))+((((4:ℕ):K)*(δ (δ (δ (torque h)))))*(W h)))-((((4:ℕ):K)*(δ (δ (δ (torque h)))))*(X h)))-((((6:ℕ):K)*((torque h)^3))*((W h)^2)))-(((((4:ℕ):K)*((torque h)^3))*(W h))*(X h)))+((((56:ℕ):K)*(torque h))*((W h)^4)))-(((((16:ℕ):K)*(torque h))*((W h)^3))*(X h)))+(((((18:ℕ):K)*(torque h))*((W h)^2))*((X h)^2)))-(((((4:ℕ):K)*(torque h))*(W h))*((X h)^3))) := rfl
  rw [z,eq]
  simp only [topH,Nat.cast_ofNat]
  ring

theorem redH (r : Remaining) (co : ConstantsIn O)
    {η v γ : K} (eq : γ=η*v) {u₀ v₀ w x d e g t f j o : ResidueField O}
    (rk : Reduces O (γ*k h) u₀)
    (rv : Reduces O (v) v₀)
    (rw : Reduces O (η*W h) w)
    (rx : Reduces O (η*X h) x)
    (rd : Reduces O (η^2*δ (X h)) d)
    (re : Reduces O (η^3*δ (δ (X h))) e)
    (rg : Reduces O (η^4*δ (δ (δ (X h)))) g)
    (rt : Reduces O (γ*torque h) t)
    (rf : Reduces O (γ*η^1*δ (torque h)) f)
    (rj : Reduces O (γ*η^2*δ (δ (torque h))) j)
    (ro : Reduces O (γ*η^3*δ (δ (δ (torque h)))) o) :
    Reduces O (η^2*γ^3*readW0q h r codeH) (topH u₀ v₀ w x d e g t f j o) := by
  rw [readH h r η v γ eq]
  have f := ((((((((((((((((((((((((((((((((((((((num O 8).mul rd).mul rf).mul (rv.pow 2)).mul rw).sub (((((num O 8).mul rd).mul rf).mul (rv.pow 2)).mul rx)).sub ((((num O 4).mul rd).mul rj).mul (rv.pow 2))).add ((((num O 2).mul rd).mul (rk.pow 2)).mul rt)).add (((((num O 18).mul rd).mul rt).mul (rv.pow 2)).mul (rw.pow 2))).sub ((((((num O 24).mul rd).mul rt).mul (rv.pow 2)).mul rw).mul rx)).add (((((num O 16).mul rd).mul rt).mul (rv.pow 2)).mul (rx.pow 2))).add ((((num O 4).mul re).mul rf).mul (rv.pow 2))).sub (((((num O 10).mul re).mul rt).mul (rv.pow 2)).mul rw)).sub (((num O 8).mul (rf.pow 2)).mul rt)).sub ((rf.mul (rk.pow 2)).mul rw)).add ((((num O 2).mul rf).mul (rk.pow 2)).mul rx)).add ((((num O 6).mul rf).mul (rt.pow 2)).mul rw)).add ((((num O 16).mul rf).mul (rt.pow 2)).mul rx)).add ((((num O 24).mul rf).mul (rv.pow 2)).mul (rw.pow 3))).sub (((((num O 46).mul rf).mul (rv.pow 2)).mul (rw.pow 2)).mul rx)).add (((((num O 14).mul rf).mul (rv.pow 2)).mul rw).mul (rx.pow 2))).add ((((num O 4).mul rg).mul rt).mul (rv.pow 2))).sub (rj.mul (rk.pow 2))).sub (((num O 8).mul rj).mul (rt.pow 2))).sub ((((num O 22).mul rj).mul (rv.pow 2)).mul (rw.pow 2))).add (((((num O 26).mul rj).mul (rv.pow 2)).mul rw).mul rx)).sub ((((num O 8).mul rj).mul (rv.pow 2)).mul (rx.pow 2))).add ((((num O 6).mul (rk.pow 2)).mul rt).mul (rw.pow 2))).sub (((((num O 12).mul (rk.pow 2)).mul rt).mul rw).mul rx)).add ((((num O 8).mul (rk.pow 2)).mul rt).mul (rx.pow 2))).add ((((num O 4).mul ro).mul (rv.pow 2)).mul rw)).sub ((((num O 4).mul ro).mul (rv.pow 2)).mul rx)).sub (((num O 6).mul (rt.pow 3)).mul (rw.pow 2))).sub ((((num O 4).mul (rt.pow 3)).mul rw).mul rx)).add ((((num O 56).mul rt).mul (rv.pow 2)).mul (rw.pow 4))).sub (((((num O 16).mul rt).mul (rv.pow 2)).mul (rw.pow 3)).mul rx)).add (((((num O 18).mul rt).mul (rv.pow 2)).mul (rw.pow 2)).mul (rx.pow 2))).sub (((((num O 4).mul rt).mul (rv.pow 2)).mul rw).mul (rx.pow 3)))
  simp only [Nat.cast_ofNat] at f
  exact f

end CommonTA
end QSR.Integration.Ord.AxisField.Lower
