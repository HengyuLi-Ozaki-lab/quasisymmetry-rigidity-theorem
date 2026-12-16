import Rows0v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace Equal0v
open FaceZ




noncomputable def corrR {F : Type} [Field F] (a b w x t f j : F) := (((((((((4*(a^2))*b)*(t^2))+((16*a)*(f^2)))+((((40*a)*f)*t)*w))-((((32*a)*f)*t)*x))+(((16*a)*j)*t))-(((8*a)*(t^2))*(w^2)))+((((8*a)*(t^2))*w)*x))

theorem readR (h : Ready u m) (r : Remaining) :
    readW0q h r codeR = corrR (realInclusion m.a) (realInclusion m.b) (W h) (X h) (torque h/k h) (δ (torque h)/k h) (δ (δ (torque h))/k h) := by
  have z : readW0q h r codeR = (((((((((((4:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*((torque h/k h)^2))+((((16:ℕ):K)*(realInclusion m.a))*((δ (torque h)/k h)^2)))+((((((40:ℕ):K)*(realInclusion m.a))*(δ (torque h)/k h))*(torque h/k h))*(W h)))-((((((32:ℕ):K)*(realInclusion m.a))*(δ (torque h)/k h))*(torque h/k h))*(X h)))+(((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (torque h))/k h))*(torque h/k h)))-(((((8:ℕ):K)*(realInclusion m.a))*((torque h/k h)^2))*((W h)^2)))+((((((8:ℕ):K)*(realInclusion m.a))*((torque h/k h)^2))*(W h))*(X h))) := rfl
  simpa only [corrR,Nat.cast_ofNat] using z

theorem redR (r : Remaining) (co : ConstantsIn O)
    {w x t f j : ResidueField O}
    (rw : Reduces O (W h) w)
    (rx : Reduces O (X h) x)
    (rt : Reduces O (torque h/k h) t)
    (rf : Reduces O (δ (torque h)/k h) f)
    (rj : Reduces O (δ (δ (torque h))/k h) j) :
    Reduces O (readW0q h r codeR) (corrR (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) w x t f j) := by
  rw [readR]
  have rs := ((((((((((num O 4).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.b:ℂ))).mul (rt.pow 2)).add (((num O 16).mul (co.specialize (m.a:ℂ))).mul (rf.pow 2))).add (((((num O 40).mul (co.specialize (m.a:ℂ))).mul rf).mul rt).mul rw)).sub (((((num O 32).mul (co.specialize (m.a:ℂ))).mul rf).mul rt).mul rx)).add ((((num O 16).mul (co.specialize (m.a:ℂ))).mul rj).mul rt)).sub ((((num O 8).mul (co.specialize (m.a:ℂ))).mul (rt.pow 2)).mul (rw.pow 2))).add (((((num O 8).mul (co.specialize (m.a:ℂ))).mul (rt.pow 2)).mul rw).mul rx))
  simp only [Nat.cast_ofNat] at rs
  exact rs

noncomputable def corrH {F : Type} [Field F] (a b w x d t f j : F) := ((((((((((((((((((-4)*a)*b)*(t^3))+(((2*a)*b)*t))+((2*d)*t))-((8*(f^2))*t))+(((6*f)*(t^2))*w))+(((16*f)*(t^2))*x))-(f*w))+((2*f)*x))-((8*j)*(t^2)))-j)-((6*(t^3))*(w^2)))-(((4*(t^3))*w)*x))+((6*t)*(w^2)))-(((12*t)*w)*x))+((8*t)*(x^2)))

theorem readH (h : Ready u m) (r : Remaining) :
    readW0q h r codeH = corrH (realInclusion m.a) (realInclusion m.b) (W h) (X h) (δ (X h)) (torque h/k h) (δ (torque h)/k h) (δ (δ (torque h))/k h) := by
  have z : readW0q h r codeH = ((((((((((((((((((-((4:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*((torque h/k h)^3))+(((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(torque h/k h)))+((((2:ℕ):K)*(δ (X h)))*(torque h/k h)))-((((8:ℕ):K)*((δ (torque h)/k h)^2))*(torque h/k h)))+(((((6:ℕ):K)*(δ (torque h)/k h))*((torque h/k h)^2))*(W h)))+(((((16:ℕ):K)*(δ (torque h)/k h))*((torque h/k h)^2))*(X h)))-((δ (torque h)/k h)*(W h)))+((((2:ℕ):K)*(δ (torque h)/k h))*(X h)))-((((8:ℕ):K)*(δ (δ (torque h))/k h))*((torque h/k h)^2)))-(δ (δ (torque h))/k h))-((((6:ℕ):K)*((torque h/k h)^3))*((W h)^2)))-(((((4:ℕ):K)*((torque h/k h)^3))*(W h))*(X h)))+((((6:ℕ):K)*(torque h/k h))*((W h)^2)))-(((((12:ℕ):K)*(torque h/k h))*(W h))*(X h)))+((((8:ℕ):K)*(torque h/k h))*((X h)^2))) := rfl
  simpa only [corrH,Nat.cast_ofNat] using z

theorem redH (r : Remaining) (co : ConstantsIn O)
    {w x d t f j : ResidueField O}
    (rw : Reduces O (W h) w)
    (rx : Reduces O (X h) x)
    (rd : Reduces O (δ (X h)) d)
    (rt : Reduces O (torque h/k h) t)
    (rf : Reduces O (δ (torque h)/k h) f)
    (rj : Reduces O (δ (δ (torque h))/k h) j) :
    Reduces O (readW0q h r codeH) (corrH (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) w x d t f j) := by
  rw [readH]
  have rs := (((((((((((((((((((num O 4).neg).mul (co.specialize (m.a:ℂ))).mul (co.specialize (m.b:ℂ))).mul (rt.pow 3)).add ((((num O 2).mul (co.specialize (m.a:ℂ))).mul (co.specialize (m.b:ℂ))).mul rt)).add (((num O 2).mul rd).mul rt)).sub (((num O 8).mul (rf.pow 2)).mul rt)).add ((((num O 6).mul rf).mul (rt.pow 2)).mul rw)).add ((((num O 16).mul rf).mul (rt.pow 2)).mul rx)).sub (rf.mul rw)).add (((num O 2).mul rf).mul rx)).sub (((num O 8).mul rj).mul (rt.pow 2))).sub rj).sub (((num O 6).mul (rt.pow 3)).mul (rw.pow 2))).sub ((((num O 4).mul (rt.pow 3)).mul rw).mul rx)).add (((num O 6).mul rt).mul (rw.pow 2))).sub ((((num O 12).mul rt).mul rw).mul rx)).add (((num O 8).mul rt).mul (rx.pow 2)))
  simp only [Nat.cast_ofNat] at rs
  exact rs

noncomputable def corrJ {F : Type} [Field F] (a b l p q r w x d t f j : F) := (((((((((((((((((((((((((((((((-48)*(a^3))*(b^2))*l)*(t^2))-((((96*(a^3))*b)*p)*(t^2)))-(((96*(a^3))*b)*(t^4)))-(((96*(a^3))*b)*(t^2)))+((((192*(a^2))*(b^2))*r)*(t^2)))+((((((144*(a^2))*b)*f)*l)*t)*w))-(((((432*(a^2))*b)*f)*q)*t))-(((((84*(a^2))*b)*l)*(t^2))*(w^2)))+(((((396*(a^2))*b)*q)*(t^2))*w))-(((384*(a^2))*d)*(t^4)))-(((576*(a^2))*d)*(t^2)))+(((3072*(a^2))*(f^2))*(t^2)))-(((((576*(a^2))*f)*p)*t)*w))-((((1440*(a^2))*f)*(t^3))*w))-((((2304*(a^2))*f)*(t^3))*x))-((((336*(a^2))*f)*t)*w))+((((480*(a^2))*f)*t)*x))+(((48*(a^2))*j)*t))+((((336*(a^2))*p)*(t^2))*(w^2)))+(((1104*(a^2))*(t^4))*(w^2)))-((((2112*(a^2))*(t^4))*w)*x))+(((1536*(a^2))*(t^4))*(x^2)))+(((672*(a^2))*(t^2))*(w^2)))-((((1824*(a^2))*(t^2))*w)*x))+(((192*(a^2))*(t^2))*(x^2)))+((((((288*a)*b)*f)*r)*t)*w))-(((((168*a)*b)*r)*(t^2))*(w^2)))

theorem readJ (h : Ready u m) (r : Remaining) :
    readW0q h r codeJ = corrJ (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h) (X h) (δ (X h)) (torque h/k h) (δ (torque h)/k h) (δ (δ (torque h))/k h) := by
  have z : readW0q h r codeJ = (((((((((((((((((((((((((((((((-((48:ℕ):K))*((realInclusion m.a)^3))*((realInclusion m.b)^2))*(realInclusion m.lam))*((torque h/k h)^2))-((((((96:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*(realInclusion (r.p₂ 0)))*((torque h/k h)^2)))-(((((96:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*((torque h/k h)^4)))-(((((96:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*((torque h/k h)^2)))+((((((192:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion (r.p₂ 2)))*((torque h/k h)^2)))+((((((((144:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(δ (torque h)/k h))*(realInclusion m.lam))*(torque h/k h))*(W h)))-(((((((432:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(δ (torque h)/k h))*(realInclusion (r.p₂ 1)))*(torque h/k h)))-(((((((84:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam))*((torque h/k h)^2))*((W h)^2)))+(((((((396:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.p₂ 1)))*((torque h/k h)^2))*(W h)))-(((((384:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*((torque h/k h)^4)))-(((((576:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*((torque h/k h)^2)))+(((((3072:ℕ):K)*((realInclusion m.a)^2))*((δ (torque h)/k h)^2))*((torque h/k h)^2)))-(((((((576:ℕ):K)*((realInclusion m.a)^2))*(δ (torque h)/k h))*(realInclusion (r.p₂ 0)))*(torque h/k h))*(W h)))-((((((1440:ℕ):K)*((realInclusion m.a)^2))*(δ (torque h)/k h))*((torque h/k h)^3))*(W h)))-((((((2304:ℕ):K)*((realInclusion m.a)^2))*(δ (torque h)/k h))*((torque h/k h)^3))*(X h)))-((((((336:ℕ):K)*((realInclusion m.a)^2))*(δ (torque h)/k h))*(torque h/k h))*(W h)))+((((((480:ℕ):K)*((realInclusion m.a)^2))*(δ (torque h)/k h))*(torque h/k h))*(X h)))+(((((48:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (torque h))/k h))*(torque h/k h)))+((((((336:ℕ):K)*((realInclusion m.a)^2))*(realInclusion (r.p₂ 0)))*((torque h/k h)^2))*((W h)^2)))+(((((1104:ℕ):K)*((realInclusion m.a)^2))*((torque h/k h)^4))*((W h)^2)))-((((((2112:ℕ):K)*((realInclusion m.a)^2))*((torque h/k h)^4))*(W h))*(X h)))+(((((1536:ℕ):K)*((realInclusion m.a)^2))*((torque h/k h)^4))*((X h)^2)))+(((((672:ℕ):K)*((realInclusion m.a)^2))*((torque h/k h)^2))*((W h)^2)))-((((((1824:ℕ):K)*((realInclusion m.a)^2))*((torque h/k h)^2))*(W h))*(X h)))+(((((192:ℕ):K)*((realInclusion m.a)^2))*((torque h/k h)^2))*((X h)^2)))+((((((((288:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(δ (torque h)/k h))*(realInclusion (r.p₂ 2)))*(torque h/k h))*(W h)))-(((((((168:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 2)))*((torque h/k h)^2))*((W h)^2))) := rfl
  simpa only [corrJ,Nat.cast_ofNat] using z

theorem redJ (r : Remaining) (co : ConstantsIn O)
    {w x d t f j : ResidueField O}
    (rw : Reduces O (W h) w)
    (rx : Reduces O (X h) x)
    (rd : Reduces O (δ (X h)) d)
    (rt : Reduces O (torque h/k h) t)
    (rf : Reduces O (δ (torque h)/k h) f)
    (rj : Reduces O (δ (δ (torque h))/k h) j) :
    Reduces O (readW0q h r codeJ) (corrJ (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) w x d t f j) := by
  rw [readJ]
  have rs := ((((((((((((((((((((((((((((((((num O 48).neg).mul ((co.specialize (m.a:ℂ)).pow 3)).mul ((co.specialize (m.b:ℂ)).pow 2)).mul (co.specialize (m.lam:ℂ))).mul (rt.pow 2)).sub (((((num O 96).mul ((co.specialize (m.a:ℂ)).pow 3)).mul (co.specialize (m.b:ℂ))).mul (co.specialize (r.p₂ 0:ℂ))).mul (rt.pow 2))).sub ((((num O 96).mul ((co.specialize (m.a:ℂ)).pow 3)).mul (co.specialize (m.b:ℂ))).mul (rt.pow 4))).sub ((((num O 96).mul ((co.specialize (m.a:ℂ)).pow 3)).mul (co.specialize (m.b:ℂ))).mul (rt.pow 2))).add (((((num O 192).mul ((co.specialize (m.a:ℂ)).pow 2)).mul ((co.specialize (m.b:ℂ)).pow 2)).mul (co.specialize (r.p₂ 2:ℂ))).mul (rt.pow 2))).add (((((((num O 144).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.b:ℂ))).mul rf).mul (co.specialize (m.lam:ℂ))).mul rt).mul rw)).sub ((((((num O 432).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.b:ℂ))).mul rf).mul (co.specialize (r.p₂ 1:ℂ))).mul rt)).sub ((((((num O 84).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.b:ℂ))).mul (co.specialize (m.lam:ℂ))).mul (rt.pow 2)).mul (rw.pow 2))).add ((((((num O 396).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.b:ℂ))).mul (co.specialize (r.p₂ 1:ℂ))).mul (rt.pow 2)).mul rw)).sub ((((num O 384).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rd).mul (rt.pow 4))).sub ((((num O 576).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rd).mul (rt.pow 2))).add ((((num O 3072).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (rf.pow 2)).mul (rt.pow 2))).sub ((((((num O 576).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rf).mul (co.specialize (r.p₂ 0:ℂ))).mul rt).mul rw)).sub (((((num O 1440).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rf).mul (rt.pow 3)).mul rw)).sub (((((num O 2304).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rf).mul (rt.pow 3)).mul rx)).sub (((((num O 336).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rf).mul rt).mul rw)).add (((((num O 480).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rf).mul rt).mul rx)).add ((((num O 48).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rj).mul rt)).add (((((num O 336).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (r.p₂ 0:ℂ))).mul (rt.pow 2)).mul (rw.pow 2))).add ((((num O 1104).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (rt.pow 4)).mul (rw.pow 2))).sub (((((num O 2112).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (rt.pow 4)).mul rw).mul rx)).add ((((num O 1536).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (rt.pow 4)).mul (rx.pow 2))).add ((((num O 672).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (rt.pow 2)).mul (rw.pow 2))).sub (((((num O 1824).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (rt.pow 2)).mul rw).mul rx)).add ((((num O 192).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (rt.pow 2)).mul (rx.pow 2))).add (((((((num O 288).mul (co.specialize (m.a:ℂ))).mul (co.specialize (m.b:ℂ))).mul rf).mul (co.specialize (r.p₂ 2:ℂ))).mul rt).mul rw)).sub ((((((num O 168).mul (co.specialize (m.a:ℂ))).mul (co.specialize (m.b:ℂ))).mul (co.specialize (r.p₂ 2:ℂ))).mul (rt.pow 2)).mul (rw.pow 2)))
  simp only [Nat.cast_ofNat] at rs
  exact rs

end Equal0v
end QSR.Integration.Ord.AxisField.Lower
