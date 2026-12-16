import Rows2f
import Check2f
import Bridge2f
import Bound2f
import Digits2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

local instance primeFinal2f : Fact (Nat.Prime 101) := ⟨by decide +kernel⟩

theorem nonzero2f : residueW2e colW2e shiftW2e fixedW2e ≠ 0 := by
  apply det_nonzero2f colW2e shiftW2e fixedW2e nr2f testFixedW2e cast_nr2f
  intro i j
  exact digits2f (shiftW2e i) val2f (nr2f i) (carry2f i) i.val j.val
    val_bound2f (bound_nr2f i) (mask2f _ _ (carry_bound2f i)) (eqs2f i)

theorem nonsingular2f : ¬ singularW2e := fun h => nonzero2f (fixed_singularW2e h)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def Curve2f : Prop :=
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
      row0W2d r p c q=0 ∧ row1W2d r p c q=0 ∧ row2W2d r p c q=0 ∧ row3W2d r p c q=0 ∧
      p+r*c=0 ∧ r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c))

theorem measured_curve2f (input : RankW2e h) : Curve2f h := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,obs⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,?_⟩
  intro mv
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  obtain ⟨tr,nr,nn,dr,dc,qc,ff,lf,rf,tf,det,cond⟩ := obs mv
  have e₀ : p+((t*v)^2/putConstant co (m.a:ℂ)^2)*c=0 :=
    Classical.byContradiction fun h => nonsingular2f (det h)
  exact ⟨tr,nr,nn,dr,dc,qc,ff,lf,rf,tf,e₀,cond e₀⟩

end QSR.Integration.Ord.AxisField.Lower


namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_curve2f (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Curve2f h := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_rankW2e w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,measured_curve2f h s⟩

end QSR.Integration


