import Final2x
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

noncomputable def FirstResponse2x (r : Remaining) : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    Reduces O ((X h)⁻¹ ^ 4 * readW0q h r PackT.rhs2o) 0 ∧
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
      p+r*c=0 ∧ r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c)) ∧
    ((putConstant co (m.a:ℂ))^2+(t*v)^2=0 →
      c=p ∧ ∃ s n b M, Null2g h O co s v t p q Q n b M ∧
        ((z2g h s ∉ O ↔ b=0) ∧ (b=0 → p= -2 ∧ q=0 ∧ n=0 ∧ M=0)) ∧
        Pair74 h O (X h)⁻¹ 1 (b-4*n) ((2-n-p)*(b-4*n)) ∧
        b=4*n ∧ p= -2 ∧ q=0 ∧ M=(2-n)*n ∧ n+1≠0 ∧
        (n≠0 → First2x.Observations h O co s n w t →
          n=2 ∧ ∃ H, Reduces O (First2x.shift h s / First2x.amp h s) H ∧
            H=1024*putConstant co (-s/2)/t^3+16-64*w/t ∧ ¬First2x.StationaryJet h O co s t H))

theorem firstResponse2x (r : Remaining) (input : Narrow2v h r) :
    FirstResponse2x h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,resp⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,?_⟩
  intro null
  obtain ⟨cp,s,n,b,M,d,po,pa,bn,hp,hq⟩ := resp null
  obtain ⟨_,flow,np⟩ := First2x.in_family g d hp hq
  refine ⟨cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,?_⟩
  intro hn
  have nw : w≠0 := by
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    have tw : Transcendental ℂ w := ind.transcendental 0
    intro eq
    rw [eq] at tw
    exact tw isAlgebraic_zero
  exact First2x.first r st g hw hu f.1.1 f.2.1 d po.1 hp hq hn nw

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_first2x (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ FirstResponse2x h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness_narrow2w w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,firstResponse2x h r t⟩

end QSR.Integration
