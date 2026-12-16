import High35

/-! Exact negation with every new estimate on the same measured fiber.
No assumption on the two lower tests or on the pole faces. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2100000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

structure MeasuredSymbols : Prop where
  quad : QuadSeq h r f
  tangent : TangentSeq h r f
  normal : NormalSeq h r f
  tail : TailSeq h r f
  radial :
    let X := Xlead h r
    let Z := Ylead h r
    f.W 1 (f.x*X 2+f.y*Z 2+((X 1)^2+(Z 1)^2)) ∧
    f.W 2 (f.x*X 3+f.y*Z 3+3*(X 1*X 2+Z 1*Z 2))
  high : HighTests h r f

theorem measured_symbols (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    MeasuredSymbols h r f := by
  have t := tangent_seq h r f rows mf
  have n := normal_cubic h r f rows mf t
  exact ⟨quad_seq h r f rows mf,t,n,tail_cubic h r f rows mf n,
    jet_radial h r f rows mf,measured_high h r f rows mf⟩

end QSR.Integration.Ord.AxisField.Third

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def SymbolFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧ Third.FourthBounds h r f ∧ Third.MeasuredSymbols h r f ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem differential_iff_symbols :
    DifferentialFailure Ω B p Ψ u ↔ SymbolFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,Third.measured_symbols h r f rows mf,af⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,_,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,b,af⟩

theorem counterexample_iff_symbols : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ SymbolFailure Ω B p ψ u := by
  rw [counterexample_iff_differential]
  simp only [differential_iff_symbols]

end QSR.Integration
