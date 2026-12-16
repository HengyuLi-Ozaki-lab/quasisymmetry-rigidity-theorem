import Pole39

/-! The angular pole alternative is necessary on genuine inputs.
The reduction to a single coefficient remains conditional on VerticalRow. -/
noncomputable section
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2000000

namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable (f : Fiber δ (inc (curvature h)) (inc (shear h)))

theorem measured_slope_cases (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    AngularPole h f ∨ OverRadial h f :=
  pole_or_finite h f (measured_extension h r f rows mf) (Third.measured_scaled h r f rows mf)

theorem measured_vertical_bound (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (row : f.VerticalRow) : OverRadial h f :=
  vertical_bound h f (measured_extension h r f rows mf) (Third.measured_scaled h r f rows mf) row

end QSR.Integration.Ord.AxisField

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def SlopeFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧ Third.FourthBounds h r f ∧ Third.MeasuredSymbols h r f ∧
      Third.LowTests h r f ∧ Third.CartesianTests h r f ∧ Third.PolarTests h r f ∧
      f.TopDrop ∧ ScaledBounds h f ∧ ThirdExtension h f ∧
      (AngularPole h f ∨ OverRadial h f) ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem extension_iff_slope :
    ExtensionFailure Ω B p Ψ u ↔ SlopeFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,
      pole_or_finite h f ext sc,af⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,_,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,af⟩

theorem counterexample_iff_slope : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ SlopeFailure Ω B p ψ u := by
  rw [counterexample_iff_extension]
  simp only [extension_iff_slope]

end QSR.Integration
