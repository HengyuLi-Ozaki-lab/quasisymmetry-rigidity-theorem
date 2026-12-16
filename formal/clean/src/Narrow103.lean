import Diff103
import KillII103
import CaseI103
import CaseII103
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ T V G B E : K}
    {t v g b d : ResidueField O}

theorem narrow103 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d) (ne : E ≠ 0)
    (rate : ρ*δ E=(1-(V-1))*E)
    (rv : Reduces O V v) (rt : Reduces O T t) (rg : Reduces O G g)
    (mE : E ∈ intrinsic h) (mV : V ∈ intrinsic h)
    (mT : T ∈ intrinsic h) (mG : G ∈ intrinsic h)
    (sol : Solved102 O ρ E T V G t v g)
    (gh : Reduces O (G*(V-1)*(V+T+G+T)/E) (next103 v (v+t+g) t g))
    (alt :
      ((v+t+g=0 ∧ t= -1-g ∧ v-1=0) ∨ (v+t+g=0 ∧ t=0 ∧ v-1= -1-g) ∨
      (v+t+g= -t ∧ g= -2*t ∧ g≠0 ∧ v-1= -1))) :
    Narrow103 v t g := by
  letI : CharZero (ResidueField O) := co.characteristic
  have rb := (rv.add rt).add rg
  obtain ⟨rt1,rb1,_,pm⟩ := sol
  change Reduces O ((V-1)*(2*(V+T+G)+G*T+2*T*(T+1))/E) (j103 (v+t+g) t g) at pm
  change Reduces O ((ρ*δ (V+T+G)-(-(1+T+2*(V-1))*(V+T+G)))/E) (-(v+t+g)+2*g+t) at rb1
  rcases alt with ⟨bz,tg,pz⟩|⟨bz,tz,pg⟩|third
  · have v1 : v=1 := sub_eq_zero.mp pz
    rw [bz] at pm gh rb
    rw [v1] at rv gh
    rw [tg] at rt gh pm
    rcases caseI103 co rt rv rg rb pm gh with e | e
    · exact .inl ⟨bz,by rw [tg,e,sub_zero],pz,e⟩
    · exact .inr (.inl ⟨bz,by rw [tg,e,sub_self],by rw [pz,e,sub_self],.inr e⟩)
  · refine .inr (.inl ⟨bz,tz,pg,?_⟩)
    by_cases ng : g=0
    · exact .inl ng
    by_cases ng' : g= -1
    · exact .inr ng'
    have vg : v= -g := by linear_combination pg
    rw [bz] at pm gh rb rb1
    rw [vg] at rv gh
    rw [tz] at rt pm gh
    rw [tz,add_zero] at rt1
    rw [neg_zero,zero_add,tz,add_zero] at rb1
    have mem := div_mem (add_mem (add_mem (add_mem mV mT) mG) mT) mE
    obtain ⟨rm,rh⟩ := caseII103 co ng ng' rv rg pm gh
    exact .inl (killII103 h co tan nd scale ne rate rv mem rt rb rg rt1 rb1 rm rh rfl)
  · exact .inr (.inr third)

end QSR.Integration.Ord.AxisField.Lower

