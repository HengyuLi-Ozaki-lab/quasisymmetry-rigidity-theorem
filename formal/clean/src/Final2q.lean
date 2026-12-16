import Star2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def Refined2q (r : Remaining) : Prop :=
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
        b=4*n ∧ ((p= -2 ∧ q=0) ∨ (p≠ -2 ∧ n=p+2 ∧ q= -p*(p+2) ∧ Start2k h r O co s p t w ∧ Sharp2k h r O co s p t w ∧
         Integrated2k h O co s p t w ∧ Response2l h r O co s p t w ∧ (p=0 → Stationary2m h r O co s t w) ∧ Obstruction2n h r O co s p t w ∧ Conflict2p h r O co s p t w ∧ ¬Cut2q h r O s)))



theorem refined2q (r : Remaining) (input : Obstructed2p h r) :
    Refined2q h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,resp⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,?_⟩
  intro null
  obtain ⟨cp,s,n,b,M,d,po,pa,bn,cases⟩ := resp null
  refine ⟨cp,s,n,b,M,d,po,pa,bn,?_⟩
  rcases cases with ok | ⟨e2,hn,hq,old,sharp,integral,force,station,blocked,test⟩
  · exact .inl ok
  refine .inr ⟨e2,hn,hq,old,sharp,integral,force,station,blocked,test,?_⟩
  obtain ⟨d₀,eq,_,_,_,tst,bad⟩ := test
  have np : p+2≠0 := fun q => e2 (eq_neg_of_add_eq_zero_left q)
  letI : CharZero (ResidueField O) := co.characteristic
  have ns : putConstant co s ≠ 0 := by
    rw [d.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero f.1.1.nt f.1.1.nv)
  exact fun cut => bad (star2q r f.1.1 hw np ns g hz ⟨eq,sharp⟩ tst cut)

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_refined2q (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Refined2q h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_obstructed2p w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,refined2q h r s⟩

end QSR.Integration
