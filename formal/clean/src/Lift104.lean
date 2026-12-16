import LiftI104
import LiftIII104
import F104
import Solve102

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ T V G E F : K}
    {t v g d : ResidueField O}

def Cases104 (O : ValuationSubring K) (T V G E F : K) (t v g : ResidueField O) :=
  let B := V+T+G
  let M := 2*B+G*T+2*T*(T+1)
  (v=1 ∧ t= -1 ∧ g=0 ∧ G≠0 ∧ Reduces O (M/G) 1 ∧ Reduces O (E/G) 0) ∨
  (v= -g ∧ t=0 ∧ (g=0 ∨ g= -1)) ∨
  (v=0 ∧ g= -2*t ∧ t≠0 ∧ Reduces O ((B+T)/E) (t-2) ∧
    Reduces O ((G+2*T)/E) (t-4+5/t) ∧ Reduces O (V/E) (2-5/t) ∧ Reduces O (F/E) (-3))

theorem lift104 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d) (ne : E ≠ 0)
    (rate : ρ*δ E=(1-(V-1))*E) (dv : ρ*δ V=F-(1+2*(V-1))*V)
    (rv : Reduces O V v) (rt : Reduces O T t) (rg : Reduces O G g)
    (mem : V/E ∈ intrinsic h)
    (dt : Pair74 h O η 1 t (d*(-(1+t)*(v+t+g)+t*g)))
    (sol : Solved102 O ρ E T V G t v g)
    (gh : Reduces O (G*(V-1)*(V+T+G+T)/E) (next103 v (v+t+g) t g))
    (narrow : Narrow103 v t g) : Cases104 O T V G E F t v g := by
  have rb := (rv.add rt).add rg
  have pm := sol.2.2.2
  change Reduces O ((V-1)*(2*(V+T+G)+G*T+2*T*(T+1))/E) (j103 (v+t+g) t g) at pm
  rcases narrow with ⟨bz,tg,pz,gz⟩|⟨_,tz,pg,gg⟩|⟨bt,gt,ng,pp⟩
  · have v1 : v=1 := sub_eq_zero.mp pz
    rw [bz] at pm gh rb
    rw [v1] at rv gh
    rw [tg] at rt gh pm
    rw [gz] at gh pm
    exact .inl ⟨v1,tg,gz,liftI104 co rt rv rb pm gh⟩
  · exact .inr (.inl ⟨by linear_combination pg,tz,gg⟩)
  · have vz : v=0 := by linear_combination pp
    have nt : t ≠ 0 := fun e => ng (by rw [gt,e,mul_zero])
    rw [bt] at pm gh dt
    rw [vz] at rv gh
    rw [gt] at rg gh pm dt
    have dt' : Pair74 h O η 1 t (d*(t*(1-t))) := by
      convert dt using 1
      ring
    obtain ⟨rH,rz,rV⟩ := liftIII104 co nt rt rv rg (B:=V+T+G) rfl pm gh
    exact .inr (.inr ⟨vz,gt,nt,rH,rz,rV,f104 h co tan nd scale ne rate rv mem nt dt' rV dv⟩)

end QSR.Integration.Ord.AxisField.Lower

