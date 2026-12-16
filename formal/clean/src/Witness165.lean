import Witness164
import AttachAN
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


noncomputable def Response165 (r : Remaining) : Prop :=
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
        (n≠0 → SingleAN.Reduced h O co s n w t ∧
          TestAL.FirstOrder h O co s r n t w ∧
          ShiftedAH.Sharp h O co s r n t w ∧ FourthAI h r O s ∧
          CubicI.ThirdBound h O s ∧ ScaleI.Bounds h O s ∧ ScaleI.Ratios h O s n ∧
          (n=2 → Reduces O (First2z.forcing h s) (2048*putConstant co (-s/4)/t^3-16) ∧
            ¬ First2z.Last h O co s w t) ∧
          (ChangeI.ObservationsN h O co s n w t →
            n=2 ∧ Reduces O (First2x.shift h s/First2x.amp h s)
              (1024*putConstant co (-s/4)/t^3+16-64*w/t) ∧ ¬ ChangeI.ThirdN h O co s w t))


theorem append165 (r : Remaining) (rows : FieldRows h r) (prev : Response164 h r) :
    Response165 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,org,keep⟩ := prev
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,org,?_⟩
  intro hn
  have nw := (CrossAJ.trans co ind (m.a:ℂ) (m.b:ℂ)).1
  exact ⟨SingleAN.reduce r rows st g hw hu f.1.1 f.2.1 d po.1 hp hq hn nw (keep hn).1,keep hn⟩

theorem forget165 (r : Remaining) (prev : Response165 h r) : Response164 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,org,keep⟩ := prev
  exact ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,org,
    fun hn => (keep hn).2⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness165 (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Response165 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness164 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,append165 h r rows t⟩

end QSR.Integration

end
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 170000

variable {Ω : Set V} {B u : Target.Field} {ψ : Scalar} {m : Mark Ω B ψ}

def Cases165 (h : Ready u m) (r : Remaining) : Prop :=
  CaseZero160 h r ∨ CaseOne160 h r ∨ (Selected80 h 2 ∧ Response165 h r)

theorem recover164 {h : Ready u m} {r : Remaining} (cases : Cases165 h r) :
    Cases164 h r := by
  rcases cases with z | o | ⟨sel,t⟩
  · exact .inl z
  · exact .inr (.inl o)
  exact .inr (.inr ⟨sel,forget165 h r t⟩)

def Realized165 : Prop :=
  ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
      m.Sections u p r ∧ FieldRows h r ∧ FourN.readW0n h r rawF2W0n = 0 ∧ Cases165 h r

theorem counterexample_iff_cases165 : (¬ QSR.Target.ConjectureA) ↔ Realized165 := by
  constructor
  · intro bad
    obtain ⟨i,hi,w⟩ := counterexample_iff_general158.mp bad
    rcases hi with rfl | rfl | rfl
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,z⟩ := witness_fiber0t w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inl z⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,o⟩ := tangentAB w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inl o)⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness165 w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inr ⟨sel,t⟩)⟩
  rintro ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,zero,cases⟩
  exact counterexample_iff_cases164.mpr ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,zero,
    recover164 cases⟩

theorem conjectureA_iff_no_cases165 : QSR.Target.ConjectureA ↔ ¬ Realized165 := by
  rw [← counterexample_iff_cases165,not_not]

end QSR.Integration
