import HighStc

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

noncomputable def lower {E : Type} [Field E] (a b l p q r w t B0 C D2 T1 T2 T3 : E) : E := ((((((((((((((((((((((-672)*B0)*(a^2))*l)*w)+(((144*B0)*(a^2))*q))+((((576*B0)*(a^2))*t)*w))-((((960*C)*(a^2))*l)*w))+(((576*C)*(a^2))*q))-((((1152*C)*(a^2))*t)*w))-((((864*D2)*(a^2))*l)*w))+((((1728*D2)*(a^2))*t)*w))-(((2496*T1)*(a^2))*w))-(((2496*T2)*(a^2))*w))-(((384*T3)*(a^2))*w))-((((2496*(a^3))*b)*l)*w))+(((1536*(a^3))*p)*w))-((1728*(a^3))*w))-((((768*(a^2))*b)*r)*w))-(((2688*(a^2))*l)*(w^3)))-(((864*(a^2))*q)*(w^2)))-(((1536*(a^2))*t)*(w^3)))

theorem grid_low (h : Ready u m) (r : Remaining) (co : ConstantsIn O)
    {w t B0 C D2 D3 D4 T1 T2 T3 : K}
    {wp tp B0p Cp D2p T1p T2p T3p : ResidueField O}
    (rw : Reduces O w wp)
    (rt : Reduces O t tp)
    (rB0 : Reduces O B0 B0p)
    (rC : Reduces O C Cp)
    (rD2 : Reduces O D2 D2p)
    (rT1 : Reduces O T1 T1p)
    (rT2 : Reduces O T2 T2p)
    (rT3 : Reduces O T3 T3p) :
    Reduces O (pval (grid h r w t B0 C D2 D3 D4 T1 T2 T3) next)
      (lower (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) wp tp B0p Cp D2p T1p T2p T3p) := by
  have val : pval (grid h r w t B0 C D2 D3 D4 T1 T2 T3) next = ((((((((((((((((((((((-((672:ℕ):K))*(B0))*((realInclusion (m.a))^2))*(realInclusion (m.lam)))*(w))+(((((144:ℕ):K)*(B0))*((realInclusion (m.a))^2))*(realInclusion (r.p₂ 1))))+((((((576:ℕ):K)*(B0))*((realInclusion (m.a))^2))*(t))*(w)))-((((((960:ℕ):K)*(C))*((realInclusion (m.a))^2))*(realInclusion (m.lam)))*(w)))+(((((576:ℕ):K)*(C))*((realInclusion (m.a))^2))*(realInclusion (r.p₂ 1))))-((((((1152:ℕ):K)*(C))*((realInclusion (m.a))^2))*(t))*(w)))-((((((864:ℕ):K)*(D2))*((realInclusion (m.a))^2))*(realInclusion (m.lam)))*(w)))+((((((1728:ℕ):K)*(D2))*((realInclusion (m.a))^2))*(t))*(w)))-(((((2496:ℕ):K)*(T1))*((realInclusion (m.a))^2))*(w)))-(((((2496:ℕ):K)*(T2))*((realInclusion (m.a))^2))*(w)))-(((((384:ℕ):K)*(T3))*((realInclusion (m.a))^2))*(w)))-((((((2496:ℕ):K)*((realInclusion (m.a))^3))*(realInclusion (m.b)))*(realInclusion (m.lam)))*(w)))+(((((1536:ℕ):K)*((realInclusion (m.a))^3))*(realInclusion (r.p₂ 0)))*(w)))-((((1728:ℕ):K)*((realInclusion (m.a))^3))*(w)))-((((((768:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.b)))*(realInclusion (r.p₂ 2)))*(w)))-(((((2688:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (m.lam)))*((w)^3)))-(((((864:ℕ):K)*((realInclusion (m.a))^2))*(realInclusion (r.p₂ 1)))*((w)^2)))-(((((1536:ℕ):K)*((realInclusion (m.a))^2))*(t))*((w)^3))) := rfl
  rw [val]
  simp only [Nat.cast_ofNat]
  have v := (((((((((((((((((((((((num O 672).neg).mul rB0).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.lam:ℂ))).mul rw).add ((((num O 144).mul rB0).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (r.p₂ 1:ℂ)))).add (((((num O 576).mul rB0).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rt).mul rw)).sub (((((num O 960).mul rC).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.lam:ℂ))).mul rw)).add ((((num O 576).mul rC).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (r.p₂ 1:ℂ)))).sub (((((num O 1152).mul rC).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rt).mul rw)).sub (((((num O 864).mul rD2).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.lam:ℂ))).mul rw)).add (((((num O 1728).mul rD2).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rt).mul rw)).sub ((((num O 2496).mul rT1).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rw)).sub ((((num O 2496).mul rT2).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rw)).sub ((((num O 384).mul rT3).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rw)).sub (((((num O 2496).mul ((co.specialize (m.a:ℂ)).pow 3)).mul (co.specialize (m.b:ℂ))).mul (co.specialize (m.lam:ℂ))).mul rw)).add ((((num O 1536).mul ((co.specialize (m.a:ℂ)).pow 3)).mul (co.specialize (r.p₂ 0:ℂ))).mul rw)).sub (((num O 1728).mul ((co.specialize (m.a:ℂ)).pow 3)).mul rw)).sub (((((num O 768).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.b:ℂ))).mul (co.specialize (r.p₂ 2:ℂ))).mul rw)).sub ((((num O 2688).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (m.lam:ℂ))).mul (rw.pow 3))).sub ((((num O 864).mul ((co.specialize (m.a:ℂ)).pow 2)).mul (co.specialize (r.p₂ 1:ℂ))).mul (rw.pow 2))).sub ((((num O 1536).mul ((co.specialize (m.a:ℂ)).pow 2)).mul rt).mul (rw.pow 3)))
  simp only [Nat.cast_ofNat] at v
  exact v

end QSR.Integration.Ord.AxisField.Lower.Delay
