import Single52

/-! No new physical premise is imposed. On the velocity branch the
missing G relation is impossible at every normalized speed pole. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining)

def StrictSpot : Prop :=
  ∃ (O : ValuationSubring K) (e : O) (v : ResidueField O),
    (∀ z ∈ Coefficients h, z ∈ O) ∧ X h ∉ O ∧ Reduces O (X h)⁻¹ 0 ∧
    e ≠ 0 ∧ CurvJet h e 2 v ∧ (e = 1 ∨ residue O e = 0 ∧ v = 1)

theorem strict_spot (branch : VelocityThree h) : StrictSpot h := by
  obtain ⟨O,base,out,small⟩ := branch.2.2.2.1
  obtain ⟨c⟩ := jerk_chart O (((X h)⁻¹)^2*δ (δ (k h))/k h)
  refine ⟨O,c.w,residue O c.T,base,out,small,c.ne,⟨c.T,?_,rfl⟩,?_⟩
  · rw [c.scaled]
    change _ = ((X h)⁻¹)^2 * (c.w:K)^1 * δ (δ (k h)) / k h
    ring
  · rcases c.chart with eq|⟨z,t⟩
    · exact .inl eq
    · exact .inr ⟨z,by rw [t,map_one]⟩

def QuarticTest : Prop :=
  VelocityThree h → StrictSpot h ∧ (¬ SingleG h) ∧ ∀ {O : ValuationSubring K},
    (∀ z ∈ Coefficients h, z ∈ O) → X h ∉ O → Reduces O (X h)⁻¹ 0 →
    ∀ {e : O} {v : ResidueField O}, CurvJet h e 2 v →
    (e = 1 ∨ residue O e = 0 ∧ v = 1) →
    ∃ i p, CurvJet h e 3 i ∧ CurvJet h e 4 p ∧ Vanish h e 4 ∧
      RowP (residue O e) v i ∧ RowDP (residue O e) v i p ∧
      (¬ QuarticZero (residue O e) v) ∧ ∀ x y z, ¬ RowG (residue O e) v i p x y z

theorem quartic_test (rows : FieldRows h r) : QuarticTest h := by
  intro branch
  exact ⟨strict_spot h branch,fun g => no_velocity_of_single h r rows g branch,
    fun {_} base out small {_} {_} jet chart => missing_g h r rows branch base out small jet chart⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def QuarticFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧ Third.FourthBounds h r f ∧ Third.MeasuredSymbols h r f ∧
      Third.LowTests h r f ∧ Third.CartesianTests h r f ∧ Third.PolarTests h r f ∧
      f.TopDrop ∧ ScaledBounds h f ∧ ThirdExtension h f ∧ DimensionTests h f ∧
      PlaceTests h r f ∧ MoreTests h r f ∧ Lower.SpeedTest h ∧ Lower.QuarticTest h ∧
      (AngularPole h f ∨ OverRadial h f) ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem speed_iff_quartic :
    SpeedFailure Ω B p Ψ u ↔ QuarticFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,vel,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,vel,
      Lower.quartic_test h r rows,cases,af⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,vel,_,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,vel,cases,af⟩

theorem counterexample_iff_quartic : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ QuarticFailure Ω B p ψ u := by
  rw [counterexample_iff_speed]
  simp only [speed_iff_quartic]

end QSR.Integration
