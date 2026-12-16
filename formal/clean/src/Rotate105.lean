import Turn105
import Mix105
import Base105
import Q105
import Y105

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {ρ E T V G σ U F L c n : K} {z g d : ResidueField O}

def Balance105 (O : ValuationSubring K) (σ E T V G U F L c n : K)
    (z g : ResidueField O) : Prop :=
  Reduces O (((V+2*T+U+G)/E-(2*c+n))/σ) z ∧
  Reduces O (((F-L+V*T-U+G*V)/E-(-2-4*c+n))/σ) (-z+2*g) ∧
  Reduces O (((T*F+2*V*U+L)/E-(1-2*c))/σ) (3*z)

theorem rotate105 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d) (unit : z=1 ∨ g=1)
    (me : E ∈ intrinsic h) (mt : T ∈ intrinsic h)
    (mv : V ∈ intrinsic h) (mg : G ∈ intrinsic h)
    (s : Seed105 O ρ E T V G σ z g) (b : Base105 O ρ E T V G σ z g)
    (mc : 8*c ∈ intrinsic h)
    (dc : Reduces O ((ρ*δ (8*c)+8*c)/σ) 0)
    (p : Reduces O ((V+2*T+U+G)/E) 0)
    (w : Reduces O ((F-L+V*T-U+G*V)/E) (-2))
    (dp : Reduces O (((F-(1+2*(V-1))*V) + 2*(U-T^2-(V-1)*T) +
      (L-(T+2*(V-1))*U) - (V-1+T)*G)/E) 0)
    (bal : Balance105 O σ E T V G U F L c n z g) : False := by
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have mB := add_mem (add_mem mv mt) mg
  have mP := sub_mem mv (one_mem _)
  have mM := add_mem (add_mem (mul_mem m2 mB) (mul_mem mg mt))
    (mul_mem (mul_mem m2 mt) (add_mem mt (one_mem _)))
  have my := div_mem (mul_mem mP mM) me
  have mq := div_mem (mul_mem mg mP) me
  have exp := mix105 co s b p w dp bal.1 bal.2.1 bal.2.2
  exact turn105 h co tan nd scale mt mg my mq mc s.sz s.sg unit b.dt b.dg
    (y105 co s b) (q105 co s b) dc exp

end QSR.Integration.Ord.AxisField.Lower

