import RawAF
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
namespace LastAF
open FaceZ





open SmallAB Equal0v
noncomputable def formR {F : Type} [Field F] (a b l p q r w x t f j : F) := (((((((((((((((-8)*(a^2))*b)*l)*t)+(((16*(a^2))*p)*t))-((24*(a^2))*(t^3)))-((16*(a^2))*t))-((((8*a)*b)*r)*t))-((((20*a)*f)*l)*w))+((((16*a)*f)*l)*x))-(((8*a)*j)*l))+((((8*a)*l)*t)*(w^2)))-(((((8*a)*l)*t)*w)*x))-((((12*a)*q)*t)*w))

theorem readTailR (h : Ready u m) (r : Remaining) :
    readW0q h r tailR = formR (realInclusion (m.a)) (realInclusion (m.b)) (realInclusion (m.lam)) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h) (X h) (torque h/k h) (δ (torque h)/k h) (δ (δ (torque h))/k h) := by
  have z : readW0q h r tailR = (((((((((((((((-((8:ℕ):K))*((realInclusion (m.a))^2))*(realInclusion (m.b)))*(realInclusion (m.lam)))*(torque h/k h))+(((((16:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (r.p₂ 0)))*(torque h/k h)))-((((24:ℕ):K)*((realInclusion (m.a))^2))*((torque h/k h)^3)))-((((16:ℕ):K)*((realInclusion (m.a))^2))*(torque h/k h)))-((((((8:ℕ):K)*(realInclusion (m.a)))*(realInclusion (m.b)))*(realInclusion (r.p₂ 2)))*(torque h/k h)))-((((((20:ℕ):K)*(realInclusion (m.a)))*(δ (torque h)/k h))*(realInclusion (m.lam)))*(W h)))+((((((16:ℕ):K)*(realInclusion (m.a)))*(δ (torque h)/k h))*(realInclusion (m.lam)))*(X h)))-(((((8:ℕ):K)*(realInclusion (m.a)))*(δ (δ (torque h))/k h))*(realInclusion (m.lam))))+((((((8:ℕ):K)*(realInclusion (m.a)))*(realInclusion (m.lam)))*(torque h/k h))*((W h)^2)))-(((((((8:ℕ):K)*(realInclusion (m.a)))*(realInclusion (m.lam)))*(torque h/k h))*(W h))*(X h)))-((((((12:ℕ):K)*(realInclusion (m.a)))*(realInclusion (r.p₂ 1)))*(torque h/k h))*(W h))) := rfl
  simpa only [formR,Nat.cast_ofNat] using z

theorem reduceTailR (r : Remaining) (co : ConstantsIn O)
    {w x t f j : ResidueField O}
    (rw : Reduces O (W h) w)
    (rx : Reduces O (X h) x)
    (rt : Reduces O (torque h/k h) t)
    (rf : Reduces O (δ (torque h)/k h) f)
    (rj : Reduces O (δ (δ (torque h))/k h) j) :
    Reduces O (readW0q h r tailR) (formR (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) w x t f j) := by
  rw [readTailR]
  have rs := ((((((((((((((((num O 8).neg).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.b:ℂ))).mul (co.specialize (m.lam:ℂ))).mul rt).add ((((num O 16).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (r.p₂ 0:ℂ))).mul rt)).sub (((num O 24).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (rt.pow 3))).sub (((num O 16).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rt)).sub (((((num O 8).mul (co.specialize (m.a:ℂ))).mul (co.specialize (m.b:ℂ))).mul (co.specialize (r.p₂ 2:ℂ))).mul rt)).sub (((((num O 20).mul (co.specialize (m.a:ℂ))).mul rf).mul (co.specialize (m.lam:ℂ))).mul rw)).add (((((num O 16).mul (co.specialize (m.a:ℂ))).mul rf).mul (co.specialize (m.lam:ℂ))).mul rx)).sub ((((num O 8).mul (co.specialize (m.a:ℂ))).mul rj).mul (co.specialize (m.lam:ℂ)))).add (((((num O 8).mul (co.specialize (m.a:ℂ))).mul (co.specialize (m.lam:ℂ))).mul rt).mul (rw.pow 2))).sub ((((((num O 8).mul (co.specialize (m.a:ℂ))).mul (co.specialize (m.lam:ℂ))).mul rt).mul rw).mul rx)).sub (((((num O 12).mul (co.specialize (m.a:ℂ))).mul (co.specialize (r.p₂ 1:ℂ))).mul rt).mul rw))
  simp only [Nat.cast_ofNat] at rs
  exact rs

end LastAF
end QSR.Integration.Ord.AxisField.Lower
