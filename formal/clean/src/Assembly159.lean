import Assembly158
import JointCases156
import Signs0s
import FinalAA
import Final2w

/-! Strengthen the three surviving realizations at their original marks. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 170000

variable {Ω : Set V} {B u : Target.Field} {ψ : Scalar} {m : Mark Ω B ψ}

def CaseZero159 (h : Ready u m) (r : Remaining) : Prop :=
  Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
    Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
    Transcendental ℂ (EndW0r.mass h) ∧ Time0s.SignedException h ∧
    PoleDataW0 h ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧
    ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
      GainsN1s h O ∧ EndpointW0r h r O

def CaseOne159 (h : Ready u m) (r : Remaining) : Prop :=
  Selected80 h 1 ∧ Transcendental ℂ (W h) ∧ CurvatureTwo h ∧ EndsW1o h ∧
    (∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (Third.k h)⁻¹ 0 →
      LiftAA.Bounded h r O) ∧
    ∃ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) ∧ Reduces O (Third.k h)⁻¹ 0 ∧
      LiftAA.Bounded h r O

def Cases159 (h : Ready u m) (r : Remaining) : Prop :=
  CaseZero159 h r ∨ CaseOne159 h r ∨ (Selected80 h 2 ∧ Narrow2v h r)

theorem recover156 {h : Ready u m} {r : Remaining} (rows : FieldRows h r)
    (cases : Cases159 h r) : Cases156 h r := by
  rcases cases with z | o | ⟨sel,t⟩
  · obtain ⟨sel,per,d,e,_,_,pole,tk,tw,b,_⟩ := z
    have q := boundsW0k h r rows e
    have peak := peakW0l r rows e q
    exact .inl ⟨sel,per,d,pole,tk,tw,b,e,q,peak,forcedW0m r rows peak,
      ends0N1p r rows e,ends0W0p r rows e,ends0N1r r rows e,weight0N1s r rows e⟩
  · obtain ⟨sel,tw,c,out,_⟩ := o
    have b := poleW1g h r rows tw c
    have q := ends1N1r r rows c out
    exact .inr (.inl ⟨sel,c.1.transcendental 0,tw,c,b,scaleW1h h r rows b,
      endW1i h r rows c b,out,ends1N1p r rows c out,ends1W0p r rows c out,
      q,zeroN1r r tw q,weight1N1s r rows c out⟩)
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,_,ind,f,obs,resp⟩ := t
  refine .inr (.inr (.inl ⟨sel,O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,obs,?_⟩))
  intro null
  obtain ⟨cp,s,n,b,M,d,po,pa,bn,ok⟩ := resp null
  exact ⟨cp,s,n,b,M,d,po,pa,bn,.inl ok⟩

def Realized159 : Prop :=
  ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
      m.Sections u p r ∧ FieldRows h r ∧ FourN.readW0n h r rawF2W0n = 0 ∧ Cases159 h r

theorem counterexample_iff_cases159 : (¬ QSR.Target.ConjectureA) ↔ Realized159 := by
  constructor
  · intro bad
    obtain ⟨i,hi,w⟩ := counterexample_iff_general158.mp bad
    rcases hi with rfl | rfl | rfl
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,z⟩ := witness_signs0s w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inl z⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,o⟩ := tangentAA w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inl o)⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,t⟩ := witness_narrow2w w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inr t)⟩
  rintro ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,zero,cases⟩
  exact counterexample_iff_cases156.mpr ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,zero,
    recover156 rows cases⟩

theorem conjectureA_iff_no_cases159 : QSR.Target.ConjectureA ↔ ¬ Realized159 := by
  rw [← counterexample_iff_cases159,not_not]

end QSR.Integration
