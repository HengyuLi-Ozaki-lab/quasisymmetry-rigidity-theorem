import Witness170
import Last1D
import FinalAE
import Final0x
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 36000000
set_option maxRecDepth 200000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def Place171 (h : Ready u m) (r : Remaining) (O : ValuationSubring K) :=
  SmallAB.Tested h r O ∧
  ((∃ T : ℂ, Bounded1.Matched h O r T) ∨
    ∃ (co : ConstantsIn O) (w x d t : ResidueField O),
      EqualAD.ConstantEnd h r co w x d t (-1) ∧ ConstAE.Outcome m r co w x d (-1) (2/3))

theorem place171 {h : Ready u m} (r : Remaining) (rows : FieldRows h r)
    (sel : Selected80 h 1) (tw : Transcendental ℂ (W h)) (fin : CurvatureTwo h)
    (prev : EndsW1o h) {O : ValuationSubring K} (base : ∀ z∈FW1g h, z∈O)
    (st : Reduces O (k h)⁻¹ 0) (a : SmallAB.Tested h r O) : Place171 h r O := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  have b := a.1.1.1
  have q := Reduces.self (⟨_,a.1.2⟩:O)
  let t := residue O ⟨_,a.1.2⟩
  change Reduces O (torque h/k h) t at q
  refine ⟨a,?_⟩
  by_cases y : t=0
  · rw [y] at q
    exact .inl (Bounded1.actual r rows tw sel fin prev base st b q)
  obtain ⟨w,x,d,p⟩ := ConstAE.actual r rows tw sel prev base st b co q y
  exact .inr ⟨co,w,x,d,t,p⟩

theorem witness171 (w : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 1 ∧ Transcendental ℂ (W h) ∧
      CurvatureTwo h ∧ EndsW1o h ∧
      (∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (Third.k h)⁻¹ 0 → Place171 h r O) ∧
      ∃ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) ∧ Reduces O (Third.k h)⁻¹ 0 ∧ Place171 h r O := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,tw,cur,prev,tng,O,base,st,a⟩ := tangentAB w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,tw,cur,prev,
    fun A b c => place171 r rows sel tw cur prev b c (tng A b c),
    O,base,st,place171 r rows sel tw cur prev base st a⟩

open Time0s Time0t EndW0r
theorem spectrum171 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
      Transcendental ℂ (mass h) ∧ Time0t.Barrier h r ∧ Time0u.Limits h r ∧ Fast0w.Modes h r ∧ Spectrum0x.Spectrum h r ∧
      PoleDataW0 h ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧
      ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
        GainsN1s h O ∧ EndpointW0r h r O := witness_spectrum0x w

end QSR.Integration
