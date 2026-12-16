import Witness163
import NullAM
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


noncomputable def NonNull164 (r : Remaining) : Prop :=
  FieldRows h r ∧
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
    (putConstant co (m.a:ℂ))^2+(t*v)^2 ≠ 0

theorem no_nonnull164 (r : Remaining) : ¬ NonNull164 h r := by
  rintro ⟨rows,O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,obs,other⟩
  exact other (CrossAM.onlyNull r rows st g hw hu ind f obs)

noncomputable def Response164 (r : Remaining) : Prop :=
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
        (n≠0 → TestAL.FirstOrder h O co s r n t w ∧
          ShiftedAH.Sharp h O co s r n t w ∧ FourthAI h r O s ∧
          CubicI.ThirdBound h O s ∧ ScaleI.Bounds h O s ∧ ScaleI.Ratios h O s n ∧
          (n=2 → Reduces O (First2z.forcing h s) (2048*putConstant co (-s/4)/t^3-16) ∧
            ¬ First2z.Last h O co s w t) ∧
          (ChangeI.ObservationsN h O co s n w t →
            n=2 ∧ Reduces O (First2x.shift h s/First2x.amp h s)
              (1024*putConstant co (-s/4)/t^3+16-64*w/t) ∧ ¬ ChangeI.ThirdN h O co s w t))

theorem append164 (r : Remaining) (rows : FieldRows h r) (v : Response163 h r) :
    Response164 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,_,obs,resp⟩ := v
  have null : (putConstant co (m.a:ℂ))^2+(t*v)^2=0 := by
    by_contra other
    exact no_nonnull164 h r ⟨rows,O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,obs,other⟩
  exact ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,resp null⟩

theorem forget164 (r : Remaining) (v : Response164 h r) : Response160 h r := by
  apply forgetCubic h r
  apply forget161 h r
  apply forget162 h r
  apply forget163 h r
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,null,cp,resp⟩ := v
  exact ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,
    ⟨fun _ => null,fun _ => cp⟩,fun mv => (mv cp).elim,fun _ => ⟨cp,resp⟩⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness164 (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Response164 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness163 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,append164 h r rows t⟩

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

def Cases164 (h : Ready u m) (r : Remaining) : Prop :=
  CaseZero160 h r ∨ CaseOne160 h r ∨ (Selected80 h 2 ∧ Response164 h r)

theorem recover160 {h : Ready u m} {r : Remaining} (cases : Cases164 h r) :
    Cases160 h r := by
  rcases cases with z | o | ⟨sel,t⟩
  · exact .inl z
  · exact .inr (.inl o)
  exact .inr (.inr ⟨sel,forget164 h r t⟩)

def Realized164 : Prop :=
  ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
      m.Sections u p r ∧ FieldRows h r ∧ FourN.readW0n h r rawF2W0n = 0 ∧ Cases164 h r

theorem counterexample_iff_cases164 : (¬ QSR.Target.ConjectureA) ↔ Realized164 := by
  constructor
  · intro bad
    obtain ⟨i,hi,w⟩ := counterexample_iff_general158.mp bad
    rcases hi with rfl | rfl | rfl
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,z⟩ := witness_fiber0t w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inl z⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,o⟩ := tangentAB w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inl o)⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness164 w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inr ⟨sel,t⟩)⟩
  rintro ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,zero,cases⟩
  exact counterexample_iff_cases160.mpr ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,zero,
    recover160 cases⟩

theorem conjectureA_iff_no_cases164 : QSR.Target.ConjectureA ↔ ¬ Realized164 := by
  rw [← counterexample_iff_cases164,not_not]

end QSR.Integration
