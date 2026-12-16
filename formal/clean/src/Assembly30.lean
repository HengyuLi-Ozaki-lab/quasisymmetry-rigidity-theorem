import Trace30
import Quad30
import Coeff30
import Lower30
import Combine30

/-! The two contracted cubic coordinates on the actual mark.
No hypothesis about the derivative of ell or about the pole faces. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def Bounds : Prop :=
  f.W 1 (GM h r) ∧ f.W 1 (GY h r) ∧
  f.W 2 (Cubic.M (fr h r) (p h r)) ∧ f.W 2 (Cubic.Y (fr h r) (p h r))

theorem bounds (rows : FieldRows h r) (mf : MeasuredFiber h f) : Bounds h r f := by
  have cf := coeff h r
  have a := quadratic h r f
  have ds : f.W 1 (δ f.s) :=
    measured_weight h (Lead.identify h r)
      (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  obtain ⟨m1,y1⟩ := contracted h r f cf a rows
  exact ⟨m1,y1,combine h r f cf (lower_bound h r f cf a ds) ds m1 y1⟩

end QSR.Integration.Ord.AxisField.Third

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def ContractedFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem filtered_iff_contracted : FilteredFailure Ω B p Ψ u ↔ ContractedFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,Third.bounds h r f rows mf,af⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,_,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,af⟩

theorem counterexample_iff_contracted : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ ContractedFailure Ω B p ψ u := by
  rw [counterexample_iff_filtered]
  simp only [filtered_iff_contracted]

end QSR.Integration
