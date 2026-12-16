import Joint49
import Eight49
import PeriodCharts49
import LowerTwo49

/-! All four results apply to the same physical input, parameters,
period and field. The remaining eight rows are not assumed. -/
noncomputable section
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3200000

namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

structure PlaceTests : Prop where
  fast : 5 ≤ Algebra.trdeg ℂ (intrinsic h) →
    ∃ (O : ValuationSubring K) (p : FastCenter h f O)
      (c : FastChart O (fastU h) (fastV h)) (d : Fast.JerkChart O ((c.e:K)^2*fastT h))
      (i3 : ResidueField O), residue O c.U = 0 ∧
        Reduces O (Fast.scaledJet h c.e d.w 3 (k h)) i3 ∧
        8*i3+2*residue O d.w*(residue O c.V)^2+40*residue O d.w*(residue O c.e)^2=0 ∧
        ¬ Fast.EightAt h f p c d i3
  general : 4 ≤ Algebra.trdeg ℂ (intrinsic h) → Fast.GeneralTest h
  three : Algebra.trdeg ℂ (intrinsic h) = 3 →
    AlgebraicIndependent ℂ ![k h,Lower.W h] ∧ (Lower.CurvatureThree h ∨ Lower.VelocityThree h)
  two : Algebra.trdeg ℂ (intrinsic h) = 2 →
    Lower.CurvatureTwo h ∨
    (Transcendental ℂ (k h) ∧
      IsAlgebraic (IntermediateField.adjoin ℂ ({k h} : Set K)) (Lower.W h) ∧
        Lower.FastTwo h (k h) (Lower.X h)) ∨
    (IsAlgebraic ℂ (k h) ∧ Lower.FastTwo h (Lower.W h) (Lower.U h))
  exactTime : ∀ {P : ℝ}, Seven h (Lead.system m.a m.b m.lam r) P →
    ∀ {x : K} {c : ℂ}, x ∈ intrinsic h → δ x = algebraMap ℂ K c → c = 0
  clock : ∀ {P : ℝ}, Seven h (Lead.system m.a m.b m.lam r) P →
    ∀ {x : K}, x ∈ intrinsic h →
    k h ^ 2 ∈ IntermediateField.adjoin ℂ {x} → j h ∈ IntermediateField.adjoin ℂ {x} →
    δ x ∈ Algebra.adjoin ℂ {x} → δ (x⁻¹) ∈ Algebra.adjoin ℂ {x⁻¹} →
    (∃ a b c : ℂ, δ x = algebraMap ℂ K a * x^2 + algebraMap ℂ K b * x + algebraMap ℂ K c ∧
      b^2 - 4*a*c = (Time.frequency P)^2) ∧
    IntermediateField.adjoin ℂ {x} = IntermediateField.adjoin ℂ {Time.circle P} ∧
    conjugateK (Time.circle P) = (Time.circle P)⁻¹

theorem measured_places (rows : FieldRows h r) (mf : MeasuredFiber h f) : PlaceTests h r f :=
  ⟨Fast.high_obstruction h r f rows mf, Fast.general_test h r f rows mf,
    Lower.three_places h r f rows mf, Lower.two_places h r f rows mf,
    fun o _ _ => Time.intrinsic_exact o.toObstruction,
    fun o _ => Time.two_chart_parameter o.toObstruction⟩

end QSR.Integration.Ord.AxisField

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def PlaceFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧ Third.FourthBounds h r f ∧ Third.MeasuredSymbols h r f ∧
      Third.LowTests h r f ∧ Third.CartesianTests h r f ∧ Third.PolarTests h r f ∧
      f.TopDrop ∧ ScaledBounds h f ∧ ThirdExtension h f ∧ DimensionTests h f ∧
      PlaceTests h r f ∧ (AngularPole h f ∨ OverRadial h f) ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem dimension_iff_place :
    DimensionFailure Ω B p Ψ u ↔ PlaceFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,
      measured_places h r f rows mf,cases,af⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,_,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,cases,af⟩

theorem counterexample_iff_place : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ PlaceFailure Ω B p ψ u := by
  rw [counterexample_iff_dimension]
  simp only [dimension_iff_place]

end QSR.Integration
