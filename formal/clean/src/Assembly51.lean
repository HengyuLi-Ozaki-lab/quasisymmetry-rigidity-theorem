import Speed51
import Ring51

/-! Transfer the first two rows on every velocity branch of the same
physical witness. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining)

def SpeedTest : Prop :=
  VelocityThree h →
  ∃ (O : ValuationSubring K) (e : O) (v i p : ResidueField O),
    (∀ z ∈ Coefficients h, z ∈ O) ∧ X h ∉ O ∧ Reduces O (X h)⁻¹ 0 ∧
    e ≠ 0 ∧ CurvJet h e 2 v ∧ (residue O e = 1 ∨ residue O e = 0 ∧ v = 1) ∧
    CurvJet h e 3 i ∧ CurvJet h e 4 p ∧ RowP (residue O e) v i ∧
    RowDP (residue O e) v i p ∧ ¬ LastThree h e v ∧
    ((∃ x y z, RowG (residue O e) v i p x y z) →
      e = 1 ∧ Reduces O (polyG (accel h)) 0 ∧
        (¬ Reduces O ((X h)⁻¹ * δ (polyG (accel h))) 0) ∧
        ¬ StableSpeed h O)

theorem speed_test (rows : FieldRows h r) : SpeedTest h := by
  intro branch
  obtain ⟨O,base,out,small⟩ := branch.2.2.2.1
  letI : CharZero (ResidueField O) := residue_charZero base
  obtain ⟨c⟩ := jerk_chart O (((X h)⁻¹)^2*δ (δ (k h))/k h)
  let e := c.w
  let v := residue O c.T
  have jet : CurvJet h e 2 v := by
    refine ⟨c.T,?_,rfl⟩
    rw [c.scaled]
    change _ = ((X h)⁻¹)^2 * (c.w:K)^1 * δ (δ (k h)) / k h
    ring
  have cases : e = 1 ∨ residue O e = 0 ∧ v = 1 := by
    rcases c.chart with eq|⟨z,t⟩
    · exact .inl eq
    · exact .inr ⟨z,by unfold v;rw [t,map_one]⟩
  have chart : residue O e = 1 ∨ residue O e = 0 ∧ v = 1 :=
    cases.imp_left (fun one => by rw [one,map_one])
  have pivots := velocity_pivots h r rows branch base out small jet
  have fail := last_three_fail h branch base out small jet chart pivots
  obtain ⟨i,p,hi,hp,a,b⟩ := pivots
  refine ⟨O,e,v,i,p,base,out,small,c.ne,jet,chart,hi,hp,a,b,fail,?_⟩
  rintro ⟨x,y,z,g⟩
  rcases cases with one|⟨zero,unit⟩
  · rw [one] at jet hi
    rw [one,map_one] at a b g
    obtain ⟨zero,failD⟩ := tangent_failure h base out jet hi a b g
    exact ⟨one,zero,failD,fun st => no_regular_g h base out small jet hi a b g
      (stable_data h branch out zero st)⟩
  · rw [zero,unit] at a b g
    exact (impossible_zero a b g).elim

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def SpeedFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧ Third.FourthBounds h r f ∧ Third.MeasuredSymbols h r f ∧
      Third.LowTests h r f ∧ Third.CartesianTests h r f ∧ Third.PolarTests h r f ∧
      f.TopDrop ∧ ScaledBounds h f ∧ ThirdExtension h f ∧ DimensionTests h f ∧
      PlaceTests h r f ∧ MoreTests h r f ∧ Lower.SpeedTest h ∧ (AngularPole h f ∨ OverRadial h f) ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem tested_iff_speed :
    TestedFailure Ω B p Ψ u ↔ SpeedFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,
      Lower.speed_test h r rows,cases,af⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,_,cases,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,sym,low,ca,po,top,sc,ext,dim,places,more,cases,af⟩

theorem counterexample_iff_speed : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ SpeedFailure Ω B p ψ u := by
  rw [counterexample_iff_tested]
  simp only [tested_iff_speed]

end QSR.Integration
