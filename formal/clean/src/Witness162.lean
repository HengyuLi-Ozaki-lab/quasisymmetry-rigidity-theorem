import Witness161
import ExcludeAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)


theorem stationary162 {O : ValuationSubring K} {co : ConstantsIn O} {w v t p c q e Q E : ResidueField O}
    (r : Remaining) (rows : FieldRows h r) (g : Tangent69 h O (X h)⁻¹)
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v])
    (f : BaseW2b h O co v t p c q e Q E) :
    c=p ↔ (putConstant co (m.a:ℂ))^2+(t*v)^2=0 := by
  constructor
  · intro cp
    by_contra other
    obtain ⟨hq,he,alt⟩ := f.2.2.2.2.2.2.2 other cp
    rcases alt with ⟨hp,_,sq⟩|⟨hp,_,sq⟩
    · exact CrossAJ.exclude r rows st g hw hu f.1.1 f.2.1 ind hp hq sq
    · exact CrossAF.exclude r rows st g hw hu f.1.1 f.2.1 hp hq sq
  · intro null
    by_contra moving
    exact (f.2.2.2.2.2.2.1 moving).1 null

noncomputable def Response162 (r : Remaining) : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    Reduces O ((X h)⁻¹ ^ 4 * readW0q h r PackT.rhs2o) 0 ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t p c q e Q E ∧
    (c=p ↔ (putConstant co (m.a:ℂ))^2+(t*v)^2=0) ∧
    (c≠p →
      letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      let a := putConstant co (m.a:ℂ)
      let r := (t*v)^2/a^2
      Transcendental ℂ r ∧ r≠0 ∧ 1+r≠0 ∧
      Pair74 h O (X h)⁻¹ 1 r (2*r*(c-p)) ∧
      r*e=ecW2d r p c q ∧ (1+r)*Q=qcW2d r p c q ∧
      row0W2d r p c q=0 ∧ row1W2d r p c q=0 ∧ row2W2d r p c q=0 ∧ row3W2d r p c q=0 ∧
      p+r*c=0 ∧ r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c)) ∧
    ((putConstant co (m.a:ℂ))^2+(t*v)^2=0 →
      c=p ∧ ∃ s n b M, Null2g h O co s v t p q Q n b M ∧
        ((z2g h s ∉ O ↔ b=0) ∧ (b=0 → p= -2 ∧ q=0 ∧ n=0 ∧ M=0)) ∧
        Pair74 h O (X h)⁻¹ 1 (b-4*n) ((2-n-p)*(b-4*n)) ∧
        b=4*n ∧ p= -2 ∧ q=0 ∧ M=(2-n)*n ∧ n+1≠0 ∧
        (n=0 → OriginAG.Limits h O s) ∧
        (n≠0 → ShiftedAH.Sharp h O co s r n t w ∧ FourthAI h r O s ∧
          CubicI.ThirdBound h O s ∧ ScaleI.Bounds h O s ∧ ScaleI.Ratios h O s n ∧
          (n=2 → Reduces O (First2z.forcing h s) (2048*putConstant co (-s/4)/t^3-16) ∧
            ¬ First2z.Last h O co s w t) ∧
          (ChangeI.ObservationsN h O co s n w t →
            n=2 ∧ Reduces O (First2x.shift h s/First2x.amp h s)
              (1024*putConstant co (-s/4)/t^3+16-64*w/t) ∧ ¬ ChangeI.ThirdN h O co s w t)))




theorem append162 (r : Remaining) (rows : FieldRows h r) (v : Response161 h r) :
    Response162 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,_,obs,resp⟩ := v
  exact ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,
    stationary162 h r rows g st hw hu ind f,obs,resp⟩

theorem forget162 (r : Remaining) (v : Response162 h r) : Response161 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,test,obs,resp⟩ := v
  exact ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,
    fun other cp => (other (test.mp cp)).elim,obs,resp⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness162 (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Response162 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness161 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,append162 h r rows t⟩

end QSR.Integration
