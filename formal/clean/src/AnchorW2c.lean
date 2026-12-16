import MotionW2c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

def EqualGrowthW2c : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t p c q e Q E ∧
    (c≠p →
      let a := putConstant co (m.a:ℂ)
      let r := (t*v)^2/a^2
      leadW2b a (t*v) p c*q + freeW2b a (t*v) p c=0 ∧ velocityW2b a (t*v) p c=0 ∧
      r≠0 ∧ 1+r≠0 ∧
      (p+r*c=0 → r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c)))

theorem measuredW2c (input : RestrictedW2b h) : EqualGrowthW2c h := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,obs⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,?_⟩
  intro mv
  obtain ⟨cfg,_,_,_,_,root,reg,_⟩ := f
  obtain ⟨l,vel⟩ := obs mv
  let a := putConstant co (m.a:ℂ)
  let r := (t*v)^2/a^2
  have na : (m.a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr m.a_ne
  have na' : a≠0 := (map_ne_zero (putConstant co)).mpr na
  have nr : r≠0 := div_ne_zero (pow_ne_zero 2 (mul_ne_zero cfg.1.nt cfg.1.nv)) (pow_ne_zero 2 na')
  have ratio : (t*v)^2=a^2*r := (mul_div_cancel₀ _ (pow_ne_zero 2 na')).symm
  have nn : 1+r≠0 := by
    intro bad
    apply (reg mv).1
    change a^2+(t*v)^2=0
    rw [ratio]
    linear_combination a^2*bad
  refine ⟨l,vel,nr,nn,?_⟩
  intro hp
  have rp : radialW2b a (t*v) p c q e=0 := by
    unfold radialW2b
    rw [add_comm]
    exact cfg.1.row
  exact classifyW2c co g (m.a:ℂ) na ratio nr nn cfg.1.dz cfg.1.dc mv hp rp root l


end QSR.Integration.Ord.AxisField.Lower


namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_classifyW2c (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ EqualGrowthW2c h := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_velocityW2b w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,measuredW2c h s⟩

end QSR.Integration
