import ActualAR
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



noncomputable def Two167 (r : Remaining) (O : ValuationSubring K) (co : ConstantsIn O)
    (s : ℂ) (n t w : ResidueField O) : Prop :=
  n=2 ∧ ¬ChangeI.ThirdN h O co s w t ∧
  ∃ ξ, Reduces O (MixedAK.Ratio h s/(X h)⁻¹) ξ ∧
    4*n^2*ξ=2*t-8*w-32*(putConstant co s/t^2) ∧
    JointAR.Readings h r O co s n t w ξ

noncomputable def Response167 (r : Remaining) : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    Reduces O ((X h)⁻¹ ^ 4 * readW0q h r PackT.rhs2o) 0 ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t p c q e Q E ∧
    (putConstant co (m.a:ℂ))^2+(t*v)^2=0 ∧
      c=p ∧ ∃ s n b M, Null2g h O co s v t p q Q n b M ∧
        ((z2g h s ∉ O ↔ b=0) ∧ (b=0 → p= -2 ∧ q=0 ∧ n=0 ∧ M=0)) ∧
        Pair74 h O (X h)⁻¹ 1 (b-4*n) ((2-n-p)*(b-4*n)) ∧
        b=4*n ∧ p= -2 ∧ q=0 ∧ M=(2-n)*n ∧ n+1≠0 ∧
        (n=0 → OriginAG.Limits h O s) ∧
        (n≠0 → Two167 h r O co s n t w ∧ OrderAO.Second h r O s ∧
          SingleAN.Reduced h O co s n w t ∧
          TestAL.FirstOrder h O co s r n t w ∧
          ShiftedAH.Sharp h O co s r n t w ∧ FourthAI h r O s ∧
          CubicI.ThirdBound h O s ∧ ScaleI.Bounds h O s ∧ ScaleI.Ratios h O s n ∧
          (n=2 → Reduces O (First2z.forcing h s) (2048*putConstant co (-s/4)/t^3-16) ∧
            ¬ First2z.Last h O co s w t) ∧
          (ChangeI.ObservationsN h O co s n w t →
            n=2 ∧ Reduces O (First2x.shift h s/First2x.amp h s)
              (1024*putConstant co (-s/4)/t^3+16-64*w/t) ∧ ¬ ChangeI.ThirdN h O co s w t))


theorem append167 (r : Remaining) (rows : FieldRows h r) (prev : Response166 h r) :
    Response167 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,org,keep⟩ := prev
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,org,?_⟩
  intro hn
  letI : CharZero (ResidueField O) := co.characteristic
  have a := keep hn
  refine ⟨?_,a⟩
  have nw := (CrossAJ.trans co ind (m.a:ℂ) (m.b:ℂ)).1
  have ord := a.2.2.1
  obtain ⟨ξ,rr,rd,_⟩ := ord
  obtain ⟨sc,read⟩ := JointAR.actual r rows st g hw hu f.1.1 f.2.1 d po.1 hp hq hn a.2.2.1 a.2.2.2.2.1 nw rr
  obtain ⟨equiv,z,rz,dz,ev⟩ := a.2.1
  obtain ⟨two,unit,_,endN⟩ := ev (equiv.mpr sc)
  refine ⟨two,endN,ξ,rr,?_,read⟩
  rw [rz.unique rd,two] at unit
  rw [two]
  unfold SingleAN.invariant at unit
  rw [div_eq_iff (mul_ne_zero (by norm_num) nw)] at unit
  norm_num at unit
  linear_combination unit

theorem forget167 (r : Remaining) (prev : Response167 h r) : Response166 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,org,keep⟩ := prev
  exact ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,org,
    fun hn => (keep hn).2⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness167 (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Response167 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness166 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,append167 h r rows t⟩

end QSR.Integration
