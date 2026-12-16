import Assembly111
import Cone112
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 56000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem corner112 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (drifts : Drifts101 h O i d u₁ z₂ u₂)
    (sol : InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ)
    (v0 : z₂/d^2=0) (t0 : u₁/d=0) (g0 : putConstant co (m.a:ℂ)*γ/(2*d)=0) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let G := a*ρ/(2*A*J)
    Test112 O E T G ∧ Cone112 O E T G := by
  intro a A Z J ρ E T G
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,nr,ne,re,p⟩ := drive
  obtain ⟨w1,f1⟩ := drifts
  obtain ⟨_,nt,nv,nu,nG,nc⟩ := lifts102 h r chart pt
  obtain ⟨de,_,_,_,_,praw⟩ := rates102 h r chart
  rw [praw,t0,add_zero] at p
  rw [t0] at nt
  rw [v0] at nv
  rw [g0] at nG
  have u0 : u₂/d^2=0 := by
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    have aux := p.mul re
    rw [div_mul_cancel₀ _ ne,mul_zero] at aux
    have eq := (((nv.add (two.mul nt)).add nu).add nG).unique aux
    linear_combination eq
  rw [v0,t0,u0] at w1
  rw [v0,t0] at f1
  simp only [mul_zero,zero_add] at w1 f1
  unfold InChart102 at sol
  dsimp only at sol
  rw [v0,t0,g0] at sol
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have nA : A ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have nJ : J ≠ 0 := chart.2.2.2.2.2.2.2.2.2.2.2.1
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ng : G ≠ 0 := div_ne_zero (mul_ne_zero na nr)
    (mul_ne_zero (mul_ne_zero two_ne_zero nA) nJ)
  have test : Test112 O E T G := by
    intro σ t g e ns ts st1 sg se
    have r0 : Reduces O (E/σ) (2*(e/2)) := by rw [mul_div_cancel₀ _ two_ne_zero]; exact se
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    have seed : Seed110 O ρ E T V U F L G σ (e/2) t g :=
      ⟨ne,re,nt,nv,nG,r0,st1,sg,p,w1,f1,sol,de⟩
    obtain ⟨ez,red⟩ := cubic111 h r rows st tan hw hu nx sm chart ns ts seed nc
    rw [ez,mul_zero,add_zero] at red
    exact ⟨(div_eq_zero_iff.mp ez).resolve_right two_ne_zero,red⟩
  exact ⟨test,cone112 co ne ng re nt nG test⟩

end QSR.Integration.Ord.AxisField.Lower

