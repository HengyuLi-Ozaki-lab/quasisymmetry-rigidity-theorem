import LinearW2b
import ProlongW2b
import FieldW2b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

def RestrictedW2b : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t p c q e Q E ∧
    (c≠p →
      let a := putConstant co (m.a:ℂ)
      leadW2b a (t*v) p c*q + freeW2b a (t*v) p c=0 ∧ velocityW2b a (t*v) p c=0)

theorem restrictW2b (lo : LowerOrderW2b h) : RestrictedW2b h := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f⟩ := lo
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,?_⟩
  intro mv
  obtain ⟨cfg,dq,_,dp,j,root,reg,_⟩ := f
  have diff := prolongW2b co g (Pair74.cst co (m.a:ℂ)) cfg.1.dz cfg.1.dp cfg.1.dc dq root
  have rp : radialW2b (putConstant co (m.a:ℂ)) (t*v) p c q e = 0 := by
    unfold radialW2b
    rw [add_comm]
    exact cfg.1.row
  exact obstructionW2b (mul_ne_zero cfg.1.nt cfg.1.nv) (reg mv).1 rp dp j root diff


end QSR.Integration.Ord.AxisField.Lower


namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_velocityW2b (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ RestrictedW2b h := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_lowerW2b w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,restrictW2b h s⟩

end QSR.Integration
