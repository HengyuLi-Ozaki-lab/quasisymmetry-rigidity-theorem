import Start2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def Screen2j : Prop :=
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
      p+r*c=0 ∧ r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c)) ∧
    ((putConstant co (m.a:ℂ))^2+(t*v)^2=0 →
      c=p ∧ ∃ s n b M, Null2g h O co s v t p q Q n b M ∧
        ((z2g h s ∉ O ↔ b=0) ∧ (b=0 → p= -2 ∧ q=0 ∧ n=0 ∧ M=0)) ∧
        Pair74 h O (X h)⁻¹ 1 (b-4*n) ((2-n-p)*(b-4*n)) ∧
        b=4*n ∧ ((p= -2 ∧ q=0) ∨ (n=p+2 ∧ q= -p*(p+2))))

theorem measured_screen2j (r : Remaining) (rows : FieldRows h r) (input : Screen2iD h) : Screen2j h := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,obs,resp⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,obs,?_⟩
  intro null
  obtain ⟨cp,s,n,b,M,r0,pole,pair,bn,tan⟩ := resp null
  letI : CharZero (ResidueField O) := co.characteristic
  have no := noIII2j r rows st g hw hu f.1.1 f.2.1 r0 pole.1 bn
  refine ⟨cp,s,n,b,M,r0,pole,pair,bn,?_⟩
  by_cases np : p= -2
  · left
    refine ⟨np,?_⟩
    by_contra nq
    rcases tan nq with ⟨_,u⟩ | ⟨_,u⟩ <;> rw [np] at u <;> norm_num at u <;> exact nq u
  right
  by_cases nq : q=0
  · rcases r0.fixed nq with ⟨u,_⟩ | ⟨hp,hn,_⟩
    · exact (np u).elim
    rcases hp with u|u
    · rw [u,nq,hn]
      norm_num
    · exact (no np (by rw [u,hn]; norm_num) (by rw [u,nq]; norm_num)).elim
  rcases tan nq with good | ⟨hn,hq⟩
  · exact good
  exact (no np hn hq).elim

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_screen2j (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Screen2j h := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_screen2iD w RankI.Compact.reject
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,measured_screen2j h r rows s⟩

end QSR.Integration
