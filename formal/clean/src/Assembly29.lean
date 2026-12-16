import Physical29
import Polar29

/-! What the measured first row and the order-four top identity buy.
Only the former is discharged on genuine inputs here. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet IsLocalRing
set_option maxHeartbeats 1500000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {r : Remaining}
variable (f : Fiber δ (inc (curvature h)) (inc (shear h)))

def FacesOnly : Prop :=
  ∀ (O : ValuationSubring K) (EV : ∀ x ∈ L h 1, x ∈ O) (c : Scale O f.s f.m)
    (l w : O), (l : K) = (c.e : K)^2 * f.ell →
    (w : K) = (c.e : K)^2 * δ f.s → residue O w = 0 →
    let N := reduceBase EV ⟨f.N,f.Nz_mem.1⟩
    let z := reduceBase EV ⟨f.z,f.Nz_mem.2⟩
    let v := f.inverseN EV
    FaceRows c.e c.s c.m l N z ∧
    FaceRows c.e c.s (c.s*v-c.m) (w*v-(c.s*v)^2-l) N (N/z)

theorem higher_of_drop (top : f.TopDrop) (faces : FacesOnly h f) : HigherRows h f := by
  intro O EV c
  exact ⟨top.monic EV c,fun l w hl hw rw => ⟨top.res EV c hl,faces O EV c l w hl hw rw⟩⟩

theorem cases_of_drop (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (alts : Alternatives h f) (drop : f.TopDrop) (faces : FacesOnly h f) :
    f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ f.ell ∈ L h 2 ∧
    ((BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) = 4) ∨
      (¬BaseIndependent h ∧ (Algebra.trdeg ℂ (intrinsic h) = 1 ∨
        Algebra.trdeg ℂ (intrinsic h) = 2 ∨ Algebra.trdeg ℂ (intrinsic h) = 3))) := by
  have eq := Lead.necessary h ((rows_iff_field h r).mpr rows)
  exact measured_cases h (Lead.identify h r) (fun s => (eq s).1) mf alts
    (higher_of_drop h f drop faces)

end QSR.Integration.Ord.AxisField

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def FilteredFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem field_iff_filtered : FieldFailure Ω B p Ψ u ↔ FilteredFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩
    exact ⟨m,r,h,sec,rows,cubic_rows h rows,idn,eq,per,f,mf,alts,rad,measured_affine h rows mf⟩
  · rintro ⟨m,r,h,sec,rows,_,idn,eq,per,f,mf,alts,rad,_⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩

theorem counterexample_iff_filtered : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ FilteredFailure Ω B p ψ u := by
  rw [counterexample_iff_field]
  simp only [field_iff_filtered]

end QSR.Integration
