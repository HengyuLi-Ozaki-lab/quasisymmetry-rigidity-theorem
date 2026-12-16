import Witness167
import PhysicalAV
import EntryAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 160000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def Response168 (r : Remaining) : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    Reduces O ((X h)⁻¹ ^ 4 * readW0q h r PackT.rhs2o) 0 ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t (-2) (-2) 0 e Q E ∧
    (putConstant co (m.a:ℂ))^2+(t*v)^2=0 ∧
    ∃ s, Null2g h O co s v t (-2) 0 Q 0 0 0 ∧ z2g h s ∉ O ∧
      OriginAS.Constraints h O s

theorem append168 (r : Remaining) (rows : FieldRows h r) (prev : Response167 h r) :
    Response168 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,org,keep⟩ := prev
  have h0 : n=0 := by
    by_contra hn
    obtain ⟨⟨two,_,ξ,rr,eq,read⟩,a⟩ := keep hn
    have nw := (CrossAJ.trans co ind (m.a:ℂ) (m.b:ℂ)).1
    exact EulerAV.noTwo r rows st g hw hu f.1.1 f.2.1 d po.1 hp hq hn a.2.2.1 rr read two eq nw
  have oc := OriginAS.localBounds r rows st g hw hu f.1.1 f.2.1 d po.1 hp hq h0
  have bz : b=0 := by rw [bn,h0,mul_zero]
  have mz : M=0 := by rw [flow,h0,mul_zero]
  have pole := po.1.mpr bz
  rw [cp,hp,hq] at f
  rw [hp,hq,h0,bz,mz] at d
  exact ⟨O,co,w,v,t,e,Q,E,g,st,hw,hu,hz,ind,f,null,s,d,pole,oc⟩

theorem forget168 (r : Remaining) (prev : Response168 h r) : Response167 h r := by
  obtain ⟨O,co,w,v,t,e,Q,E,g,st,hw,hu,hz,ind,f,null,s,d,pole,oc⟩ := prev
  refine ⟨O,co,w,v,t,-2,-2,0,e,Q,E,g,st,hw,hu,hz,ind,f,null,rfl,s,0,0,0,d,
    ⟨iff_of_true pole rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩,?_,?_,rfl,rfl,?_,?_,
    fun _ => oc.limits,fun hn => False.elim (hn rfl)⟩
  · simpa using CubicI.pn h O (X h)⁻¹ 0
  · ring
  · ring
  · simp

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness168 (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Response168 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness167 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,append168 h r rows t⟩

end QSR.Integration
