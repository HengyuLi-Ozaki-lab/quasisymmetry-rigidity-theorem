import EntryBB
import ActualBF
import Witness168
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack OriginAG OriginAS First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 160000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def Response169 (r : Remaining) : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    Reduces O ((X h)⁻¹ ^ 4 * readW0q h r PackT.rhs2o) 0 ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t (-2) (-2) 0 e Q E ∧
    (putConstant co (m.a:ℂ))^2+(t*v)^2=0 ∧
    ∃ s, Null2g h O co s v t (-2) 0 Q 0 0 0 ∧ z2g h s ∉ O ∧
      OriginAS.Constraints h O s ∧ TangentCone h O s ∧
      z2g h s ∈ intrinsic h ∧ putConstant co s ≠ 0 ∧ w ≠ 0 ∧
      (∃ σ : ℕ → K, Physical h s O r σ) ∧
      ((Tiny134 O ((originE h s)^2) (originA h s) ∧ Tiny134 O ((originE h s)^2) (shift h s) ∧
        (Reduces O (originX h/originE h s) 0 ∨ Reduces O (originX h/originE h s) (1/4))) ∨
        InteriorBB h O s)

theorem append169 (r : Remaining) (rows : FieldRows h r) (prev : Response168 h r) :
    Response169 h r := by
  obtain ⟨O,co,w,v,t,e,Q,E,g,st,hw,hu,hz,ind,f,null,s,d,pole,oc⟩ := prev
  letI : CharZero (ResidueField O) := co.characteristic
  have nw := (CrossAJ.trans co ind (m.a:ℂ) (m.b:ℂ)).1
  have face := f.1.1
  have dq := f.2.1
  have hs : putConstant co s≠0 := by
    rw [d.sign];exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have mz := (jet2g g st hw hu face dq s d.sign).zmem
  have cone : TangentCone h O s := (localCone r rows st g hw hu face dq d (iff_of_true pole rfl) rfl rfl rfl).2
  obtain ⟨σ,a⟩ := dataOf r rows st g hw hu face dq d oc.limits.chart
  refine ⟨O,co,w,v,t,e,Q,E,g,st,hw,hu,hz,ind,f,null,s,d,pole,oc,cone,mz,hs,nw,⟨σ,a⟩,?_⟩
  rcases cone.split oc hs with ⟨ha,hh,h0|h8|h4⟩|t
  · exact .inl ⟨ha,hh,.inl h0⟩
  · exact (CornerBF.impossible a rows st g oc.limits.chart hw hu face mz d.nonzero hs ha hh h8).elim
  · exact .inl ⟨ha,hh,.inr h4⟩
  · exact .inr t

theorem forget169 (r : Remaining) (prev : Response169 h r) : Response168 h r := by
  obtain ⟨O,co,w,v,t,e,Q,E,g,st,hw,hu,hz,ind,f,null,s,d,pole,oc,rest⟩ := prev
  exact ⟨O,co,w,v,t,e,Q,E,g,st,hw,hu,hz,ind,f,null,s,d,pole,oc⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness169 (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Response169 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness168 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,append169 h r rows t⟩

end QSR.Integration
