import Assembly57
import End58

/-! Keep all normalized derivatives and all seven equations at one
and the same high-dimensional center. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def JetFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧ Third.FourthBounds h r f ∧ Third.MeasuredSymbols h r f ∧
      Third.LowTests h r f ∧ Third.CartesianTests h r f ∧ Third.PolarTests h r f ∧
      f.TopDrop ∧ ScaledBounds h f ∧ ThirdExtension h f ∧ DimensionTests h f ∧
      PlaceTests h r f ∧ MoreTests h r f ∧ ¬ Lower.VelocityThree h ∧
      (Algebra.trdeg ℂ (intrinsic h) = 3 → Lower.CurvatureThree h) ∧
      (5 ≤ Algebra.trdeg ℂ (intrinsic h) → Fast.MissingSix h f) ∧
      (5 ≤ Algebra.trdeg ℂ (intrinsic h) → Fast.MissingTwo h f) ∧
      (5 ≤ Algebra.trdeg ℂ (intrinsic h) → Fast.LastFailure h f) ∧
      (AngularPole h f ∨ OverRadial h f) ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m




theorem two_rows_iff_jet :
    TwoRowFailure Ω B p Ψ u ↔ JetFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,nv,ct,six,two,rest⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,nv,ct,six,two,
      Fast.last_failure h r f rows mf,rest⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,nv,ct,six,two,_,rest⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,nv,ct,six,two,rest⟩

theorem counterexample_iff_jet : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ JetFailure Ω B p ψ u := by
  rw [counterexample_iff_two_rows]
  simp only [two_rows_iff_jet]

end QSR.Integration
