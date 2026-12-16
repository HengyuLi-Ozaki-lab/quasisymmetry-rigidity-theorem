import Classify46

/-! The exact negation of the original statement, with all dimension
tests attached to the very same measured object. -/
noncomputable section
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2200000

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def DimensionFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧ Third.FourthBounds h r f ∧ Third.MeasuredSymbols h r f ∧
      Third.LowTests h r f ∧ Third.CartesianTests h r f ∧ Third.PolarTests h r f ∧
      f.TopDrop ∧ ScaledBounds h f ∧ ThirdExtension h f ∧ DimensionTests h f ∧
      (AngularPole h f ∨ OverRadial h f) ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem slope_iff_dimension :
    SlopeFailure Ω B p Ψ u ↔ DimensionFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,
      measured_dimensions h r f rows mf,cases,af⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,_,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,cases,af⟩

theorem counterexample_iff_dimension : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ DimensionFailure Ω B p ψ u := by
  rw [counterexample_iff_slope]
  simp only [slope_iff_dimension]

end QSR.Integration
