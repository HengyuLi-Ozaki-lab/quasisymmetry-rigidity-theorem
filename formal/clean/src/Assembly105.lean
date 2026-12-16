import Rotate105
import Spin105
import DP105
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 54000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


/-- A local property of these true jets, to be established by the raw
equations. Each reduced numerator uses the same scale, field and clock. -/
def Transfer105 (O : ValuationSubring K) (i : ℂ) : Prop :=
  let a := realInclusion m.a
  let A := (k h)⁻¹^2
  let Z := big95 h i
  let J := little95 h i
  let ρ := Z/δ Z
  let E := ρ*Z/(2*a)
  let T := ρ*δ J/J
  let V := ρ^2*δ^[2] Z/Z
  let U := ρ^2*δ^[2] J/J
  let F := ρ^3*δ^[3] Z/Z
  let L := ρ^3*δ^[3] J/J
  let G := a*ρ/(2*A*J)
  let c := algebraMap ℂ K i*a^2*A/Z
  let n := a^2/(A*Z^2)
  ∀ (σ : K) (z g : ResidueField O), σ ≠ 0 → Reduces O σ 0 →
    Seed105 O ρ E T V G σ z g → Base105 O ρ E T V G σ z g →
    Reduces O ((V+2*T+U+G)/E) 0 → Reduces O ((F-L+V*T-U+G*V)/E) (-2) →
    Balance105 O σ E T V G U F L c n z g

theorem not_I105 {co : ConstantsIn O} {i : ℂ} {v b d u₁ z₂ u₂ γ : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (chart : Chart95 h r O co v η i b d) (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (drifts : Drifts101 h O i d u₁ z₂ u₂)
    (sol : InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ)
    (test : Transfer105 h O i) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let G := a*ρ/(2*A*J)
    let M := 2*(V+T+G)+G*T+2*T*(T+1)
    z₂/d^2=1 → u₁/d= -1 → putConstant co (m.a:ℂ)*γ/(2*d)=0 →
    G≠0 → Reduces O (M/G) 1 → Reduces O (E/G) 0 → False := by
  intro a A Z J ρ E T V G M v1 t1 gz ng rm re
  letI : CharZero (ResidueField O) := co.characteristic
  have nd := chart.2.2.2.2.1
  obtain ⟨_,_,ne,tiny,p⟩ := drive
  obtain ⟨w,_⟩ := drifts
  obtain ⟨_,me,mt,mv,mu,mg⟩ := memory102 h r chart
  obtain ⟨scale,nt,nv,nu,nG,nc⟩ := lifts102 h r chart pt
  obtain ⟨de,dt,dv,du,dg,praw⟩ := rates102 h r chart
  rw [praw,t1,add_neg_cancel] at p
  rw [t1] at nt
  rw [v1] at nv
  rw [gz] at nG
  have u1 : u₂/d^2=1 := by
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    have aux := p.mul tiny
    rw [div_mul_cancel₀ _ ne,zero_mul] at aux
    have eq := (((nv.add (two.mul nt)).add nu).add nG).unique aux
    linear_combination eq
  rw [v1,t1,u1] at w
  rw [show -(4*(1:ResidueField O)+5*(-1)+2*1+1) = -2 by ring] at w
  obtain ⟨σ,z,g,ns,ts,sz,sg,unit⟩ := direction105 ng nt nG
  unfold InChart102 at sol
  dsimp only at sol
  rw [v1,t1,gz] at sol
  have seed : Seed105 O ρ E T V G σ z g :=
    ⟨ne,ng,nt,nv,nG,sz,sg,rm,re,de,sol⟩
  have base := base105 co seed
  obtain ⟨mc,dc⟩ := spin105 h r st chart ne nc base.ee
  have dp := dp105 h tan nd scale co seed (pmem102 h mt mv mu mg me) nc p dt dv du dg
  have bal := test σ z g ns ts seed base p w
  exact rotate105 h co tan nd scale unit me mt mv mg seed base mc dc p w dp bal

end QSR.Integration.Ord.AxisField.Lower

