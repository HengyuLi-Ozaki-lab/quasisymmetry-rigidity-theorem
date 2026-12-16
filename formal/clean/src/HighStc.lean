import SliceStc

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Delay
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 880000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa StationaryStrong

noncomputable def core {E : Type} [Field E] (p0 p1 p2 q0 q1 q2 w t : E) : E :=
  p0+p1*w+p2*w^2+t*(q0+q1*w+q2*w^2)
noncomputable def coreW {E : Type} [Field E] (p0 p1 p2 q0 q1 q2 w t : E) : E :=
  p1+2*p2*w+t*(q1+2*q2*w)
noncomputable def express {E : Type} [Field E] (a l t b c d f g j M : E) : E :=
  M+192*a^2*((l-2*t)*(3*b+2*c+d)+2*(2*f+2*g+j))
noncomputable def primitive {E : Type} [Field E] (a l t b c f g j M : E) : E :=
  M+192*a^2*((l-2*t)*(b+2*c+f)+2*(g+j))

noncomputable def coef0 {E : Type} [Field E] (a b l K p q r m0 m1 m2 f0 f1 f2 f3 : E) : E :=
  ((((((((((((((((288*K)*(a^3))*b)-(((48*(a^3))*(b^2))*(l^2)))+((((96*(a^3))*b)*l)*p))+(((1584*(a^3))*b)*l))+((1152*(a^3))*f0))-((3072*(a^3))*m0))-((3648*(a^3))*p))+(2496*(a^3)))+((((96*(a^2))*(b^2))*l)*r))-(((384*(a^2))*b)*f2))+(((768*(a^2))*b)*m2))-((((192*(a^2))*b)*p)*r))+(((480*(a^2))*b)*(q^2)))+(((1440*(a^2))*b)*r))
noncomputable def coef1 {E : Type} [Field E] (a b l K p q r m0 m1 m2 f0 f1 f2 f3 : E) : E :=
  ((((((((((288*(a^2))*b)*l)*q)-((1152*(a^2))*f1))+((3456*(a^2))*m1))+(((576*(a^2))*p)*q))+((2592*(a^2))*q))+(((1152*a)*b)*f3))-((((1152*a)*b)*q)*r))
noncomputable def coef2 {E : Type} [Field E] (a b l K p q r m0 m1 m2 f0 f1 f2 f3 : E) : E :=
  (((((((((((((-96)*K)*(a^2))-(((48*(a^2))*b)*(l^2)))+(((384*(a^2))*l)*p))+((1440*(a^2))*l))-((((192*a)*b)*l)*r))+((768*a)*f2))-((3072*a)*m2))-(((768*a)*p)*r))-((96*a)*(q^2)))-((1536*a)*r))+((576*b)*(r^2)))
noncomputable def coef3 {E : Type} [Field E] (a b l K p q r m0 m1 m2 f0 f1 f2 f3 : E) : E :=
  ((((((192*(a^3))*(b^2))*l)+(((384*(a^3))*b)*p))-((1728*(a^3))*b))-(((768*(a^2))*(b^2))*r))
noncomputable def coef4 {E : Type} [Field E] (a b l K p q r m0 m1 m2 f0 f1 f2 f3 : E) : E :=
  ((((-1152)*(a^2))*b)*q)
noncomputable def coef5 {E : Type} [Field E] (a b l K p q r m0 m1 m2 f0 f1 f2 f3 : E) : E :=
  ((((((192*(a^2))*b)*l)-((768*(a^2))*p))+(1152*(a^2)))+(((384*a)*b)*r))

theorem grid_high (h : Ready u m) (r : Remaining)
    (w t B0 C D2 D3 D4 T1 T2 T3 : K) :
    pval (grid h r w t B0 C D2 D3 D4 T1 T2 T3) high =
    express (realInclusion m.a) (realInclusion m.lam) t B0 D2 D3 T1 T2 T3
      (core (realInclusion (coef0 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (realInclusion (coef1 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (realInclusion (coef2 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (realInclusion (coef3 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (realInclusion (coef4 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (realInclusion (coef5 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) w t) := by
  have val : pval (grid h r w t B0 C D2 D3 D4 T1 T2 T3) high = ((((((((((((((((((((((((((((((((((((((((((((((((((((((576:ℕ):K)*(B0))*((realInclusion (m.a))^2))*(realInclusion (m.lam)))-(((((1152:ℕ):K)*(B0))*((realInclusion (m.a))^2))*(t)))+(((((384:ℕ):K)*(D2))*((realInclusion (m.a))^2))*(realInclusion (m.lam))))-(((((768:ℕ):K)*(D2))*((realInclusion (m.a))^2))*(t)))+(((((192:ℕ):K)*(D3))*((realInclusion (m.a))^2))*(realInclusion (m.lam))))-(((((384:ℕ):K)*(D3))*((realInclusion (m.a))^2))*(t)))+(((((288:ℕ):K)*(realInclusion (r.K₀)))*((realInclusion (m.a))^3))*(realInclusion (m.b))))-(((((96:ℕ):K)*(realInclusion (r.K₀)))*((realInclusion (m.a))^2))*((w)^2)))+((((768:ℕ):K)*(T1))*((realInclusion (m.a))^2)))+((((768:ℕ):K)*(T2))*((realInclusion (m.a))^2)))+((((384:ℕ):K)*(T3))*((realInclusion (m.a))^2)))-(((((48:ℕ):K)*((realInclusion (m.a))^3))*((realInclusion (m.b))^2))*((realInclusion (m.lam))^2)))+((((((192:ℕ):K)*((realInclusion (m.a))^3))*((realInclusion (m.b))^2))*(realInclusion (m.lam)))*(t)))+((((((96:ℕ):K)*((realInclusion (m.a))^3))*(realInclusion (m.b)))*(realInclusion (m.lam)))*(realInclusion (r.p₂ 0))))+(((((1584:ℕ):K)*((realInclusion (m.a))^3))*(realInclusion (m.b)))*(realInclusion (m.lam))))+((((((384:ℕ):K)*((realInclusion (m.a))^3))*(realInclusion (m.b)))*(realInclusion (r.p₂ 0)))*(t)))-(((((1728:ℕ):K)*((realInclusion (m.a))^3))*(realInclusion (m.b)))*(t)))+((((1152:ℕ):K)*((realInclusion (m.a))^3))*(realInclusion (r.f₃ 0))))-((((3072:ℕ):K)*((realInclusion (m.a))^3))*(realInclusion (r.m₂ 0))))-((((3648:ℕ):K)*((realInclusion (m.a))^3))*(realInclusion (r.p₂ 0))))+(((2496:ℕ):K)*((realInclusion (m.a))^3)))+((((((96:ℕ):K)*((realInclusion (m.a))^2))*((realInclusion (m.b))^2))*(realInclusion (m.lam)))*(realInclusion (r.p₂ 2))))-((((((768:ℕ):K)*((realInclusion (m.a))^2))*((realInclusion (m.b))^2))*(realInclusion (r.p₂ 2)))*(t)))-(((((384:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*(realInclusion (r.f₃ 2))))-((((((48:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*((realInclusion (m.lam))^2))*((w)^2)))+(((((((288:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*(realInclusion (m.lam)))*(realInclusion (r.p₂ 1)))*(w)))+(((((((192:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*(realInclusion (m.lam)))*(t))*((w)^2)))+(((((768:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*(realInclusion (r.m₂ 2))))-((((((192:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 2))))+(((((480:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*((realInclusion (r.p₂ 1))^2)))-(((((((1152:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*(realInclusion (r.p₂ 1)))*(t))*(w)))+(((((1440:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*(realInclusion (r.p₂ 2))))-(((((1152:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (r.f₃ 1)))*(w)))+((((((384:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.lam)))*(realInclusion (r.p₂ 0)))*((w)^2)))+(((((1440:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.lam)))*((w)^2)))+(((((3456:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (r.m₂ 1)))*(w)))+((((((576:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 1)))*(w)))-((((((768:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (r.p₂ 0)))*(t))*((w)^2)))+(((((2592:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (r.p₂ 1)))*(w)))+(((((1152:ℕ):K)*((realInclusion (m.a))^2))*(t))*((w)^2)))+((((((1152:ℕ):K)*(realInclusion (m.a)))*(realInclusion (m.b)))*(realInclusion (r.f₃ 3)))*(w)))-(((((((192:ℕ):K)*(realInclusion (m.a)))*(realInclusion (m.b)))*(realInclusion (m.lam)))*(realInclusion (r.p₂ 2)))*((w)^2)))-(((((((1152:ℕ):K)*(realInclusion (m.a)))*(realInclusion (m.b)))*(realInclusion (r.p₂ 1)))*(realInclusion (r.p₂ 2)))*(w)))+(((((((384:ℕ):K)*(realInclusion (m.a)))*(realInclusion (m.b)))*(realInclusion (r.p₂ 2)))*(t))*((w)^2)))+(((((768:ℕ):K)*(realInclusion (m.a)))*(realInclusion (r.f₃ 2)))*((w)^2)))-(((((3072:ℕ):K)*(realInclusion (m.a)))*(realInclusion (r.m₂ 2)))*((w)^2)))-((((((768:ℕ):K)*(realInclusion (m.a)))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 2)))*((w)^2)))-(((((96:ℕ):K)*(realInclusion (m.a)))*((realInclusion (r.p₂ 1))^2))*((w)^2)))-(((((1536:ℕ):K)*(realInclusion (m.a)))*(realInclusion (r.p₂ 2)))*((w)^2)))+(((((576:ℕ):K)*(realInclusion (m.b)))*((realInclusion (r.p₂ 2))^2))*((w)^2))) := rfl
  rw [val]
  unfold express core coef0 coef1 coef2 coef3 coef4 coef5
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,Nat.cast_ofNat]
  ring

end QSR.Integration.Ord.AxisField.Lower.Delay
