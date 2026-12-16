import Diff1W2d
import NextW2d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

def ThreeRowsW2d : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t p c q e Q E ∧
    (c≠p →
      letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      let a := putConstant co (m.a:ℂ)
      let r := (t*v)^2/a^2
      Transcendental ℂ r ∧ r≠0 ∧ 1+r≠0 ∧
      Pair74 h O (X h)⁻¹ 1 r (2*r*(c-p)) ∧
      r*e=ecW2d r p c q ∧ (1+r)*Q=qcW2d r p c q ∧
      row0W2d r p c q=0 ∧ row1W2d r p c q=0 ∧ row2W2d r p c q=0 ∧
      (p+r*c=0 → r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c)))

theorem measuredW2d (input : EqualGrowthW2c h) : ThreeRowsW2d h := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,obs⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,?_⟩
  intro mv
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  obtain ⟨cfg,dq,_,rate,ang,root,_,_⟩ := f
  obtain ⟨l,_,nr,nn,cond⟩ := obs mv
  let a := putConstant co (m.a:ℂ)
  let r := (t*v)^2/a^2
  have na : a≠0 := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ratio : (t*v)^2=a^2*r := (mul_div_cancel₀ _ (pow_ne_zero 2 na)).symm
  have dr : Pair74 h O (X h)⁻¹ 1 r (2*r*(c-p)) := by
    have k := Pair74.cst (h:=h) (η:=(X h)⁻¹) co (((m.a:ℂ)^2)⁻¹)
    rw [map_inv₀,map_pow] at k
    change Pair74 h O (X h)⁻¹ 1 ((a^2)⁻¹) 0 at k
    have d := k.times (cfg.1.dz.times cfg.1.dz)
    change Pair74 h O (X h)⁻¹ 1 ((a^2)⁻¹*(t*v*(t*v))) _ at d
    rw [show t*v*(t*v)=a^2*r by rw [← sq];exact ratio,
      inv_mul_cancel_left₀ (pow_ne_zero 2 na)] at d
    convert d using 1
    field_simp
    linear_combination -2*(c-p)*ratio
  have tr : Transcendental ℂ r := transcendentalW2c co g dr
    (mul_ne_zero (mul_ne_zero two_ne_zero nr) (sub_ne_zero.mpr mv))
  have rp : radialW2b a (t*v) p c q e=0 := by
    unfold radialW2b
    rw [add_comm]
    exact cfg.1.row
  obtain ⟨dc,qc,ff,lf⟩ := realW2d na ratio rp rate ang root l
  have d := d1W2d co dr cfg.1.dp cfg.1.dc dq g lf
  exact ⟨tr,nr,nn,dr,dc,qc,ff,lf,nextW2d nr dc qc ff d,cond⟩


end QSR.Integration.Ord.AxisField.Lower


namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_threeW2d (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ ThreeRowsW2d h := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_classifyW2c w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,measuredW2d h s⟩

end QSR.Integration
