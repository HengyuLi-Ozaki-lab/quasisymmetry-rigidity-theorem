import Tail50
import PeriodEnds50
import LowerClose50

/-! Necessary consequences for one and the same original witness.
Neither the high residue transfer nor a rational clock is assumed. -/
noncomputable section
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3200000
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Time
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

structure MoreTests : Prop where
  fast : 5 ≤ Algebra.trdeg ℂ (intrinsic h) → ¬ Fast.ResidualTests h r f
  velocity : VelocityThree h →
    ∃ (O : ValuationSubring K) (e : O) (r : ResidueField O),
      (∀ z ∈ Coefficients h, z ∈ O) ∧ X h ∉ O ∧ Reduces O (X h)⁻¹ 0 ∧
      e ≠ 0 ∧ CurvJet h e 2 r ∧ (residue O e = 1 ∨ residue O e = 0 ∧ r = 1) ∧
      Reduces O (δ (δ (j h)) / X h^2) 0 ∧ ¬ ResidueTransfer h e r
  ending : ∀ {P : ℝ}, Seven h (Lead.system m.a m.b m.lam r) P →
    k h^2 ∈ IntermediateField.adjoin ℂ {circle P} →
    j h ∈ IntermediateField.adjoin ℂ {circle P} →
    ∃ (O : ValuationSubring K) (g : ClockPlace O (circle P) (frequency P)),
      ClockPlace (O.comap conjugateK) (circle P)⁻¹ (-(frequency P)) ∧
      (k h^2 ∉ O →
        (∃ n : ℤ, n < 0 ∧ Reduces O (δ (k h^2) / k h^2)
          (putConstant g.base ((n:ℂ)*frequency P))) ∧
        (AxisField.Lower.W h ∉ O →
          Reduces O (2*AxisField.Lower.U h / (AxisField.Lower.W h)^2) (-1) ∧
          AxisField.Lower.U h ∉ O) ∧
        (Reduces O (AxisField.Lower.U h) 0 →
          ∀ p q : Polynomial ℂ, AxisField.Lower.W h ≠
            Polynomial.aeval (circle P) p + Polynomial.aeval (circle P)⁻¹ q))

theorem measured_more (rows : FieldRows h r) (mf : MeasuredFiber h f) : MoreTests h r f :=
  ⟨Fast.high_failure h r f rows mf, Lower.velocity_obstruction h,
    fun o => Time.measured_clock_end o.toObstruction⟩

end QSR.Integration.Ord.AxisField

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def TestedFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧ Third.FourthBounds h r f ∧ Third.MeasuredSymbols h r f ∧
      Third.LowTests h r f ∧ Third.CartesianTests h r f ∧ Third.PolarTests h r f ∧
      f.TopDrop ∧ ScaledBounds h f ∧ ThirdExtension h f ∧ DimensionTests h f ∧
      PlaceTests h r f ∧ MoreTests h r f ∧ (AngularPole h f ∨ OverRadial h f) ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem place_iff_tested :
    PlaceFailure Ω B p Ψ u ↔ TestedFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,
      measured_more h r f rows mf,cases,af⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,_,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,cases,af⟩

theorem counterexample_iff_tested : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ TestedFailure Ω B p ψ u := by
  rw [counterexample_iff_place]
  simp only [place_iff_tested]

end QSR.Integration
