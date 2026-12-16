import Residual2z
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

noncomputable def Response2z (r : Remaining) : Prop :=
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
            H=1024*putConstant co (-s/2)/t^3+16-64*w/t ∧ ¬First2x.StationaryJet h O co s t H ∧ ¬First2z.Last h O co s w t))

theorem response2z (r : Remaining) (input : FirstResponse2x h r) :
    Response2z h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,resp⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,?_⟩
  intro null
  obtain ⟨cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,reason⟩ := resp null
  refine ⟨cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,?_⟩
  intro hn rel
  obtain ⟨two,H,hd,eq,bad⟩ := reason hn rel
  refine ⟨two,H,hd,eq,bad,?_⟩
  have nw : w≠0 := by
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    have tw : Transcendental ℂ w := ind.transcendental 0
    intro eq
    rw [eq] at tw
    exact tw isAlgebraic_zero
  have face := f.1.1
  have na := (First2x.coordinates r st g hw hu face f.2.1 d po.1 hp hq hn).2.1
  have mz := (jet2g g st hw hu face f.2.1 s d.sign).zmem
  have pp := face.curvature
  have mc := d.rate
  rw [hp] at pp
  rw [two] at mc
  exact fun last => bad (First2z.read_last face.nt nw mz d.nonzero na pp mc hd last)

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_response2z (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Response2z h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness_first2x w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,response2z h r t⟩

end QSR.Integration
