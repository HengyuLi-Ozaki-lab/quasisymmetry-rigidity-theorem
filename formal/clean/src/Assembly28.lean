import Layers28
import Real28

/-! Exact transfer for a fixed mark. The reverse direction only recovers
the coefficient equations on this same mark. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
set_option maxHeartbeats 1600000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem real_reflect {q : m.interval → ℝ} {z : K} (e : (realBridge h).rel q z)
    (hz : z = 0) (s : m.interval) : q s = 0 := by
  obtain ⟨a,ha,ea⟩ := e
  have h0 : a = 0 := inc_injective (ha.trans (hz.trans (map_zero inc).symm))
  have y := ea s.val
  rw [h0] at y
  exact Complex.ofReal_eq_zero.mp (show (q s : ℂ) = 0 from y.symm)

def FieldRows : Prop := six (frame (domainParams h r)) (completeLayers (domainParams h r))

theorem rows_iff_field : m.CorrectRows r ↔ FieldRows h r :=
  (domain_data h r).six_iff (fun e hz => real_reflect h e hz)

theorem actual_X (rows : m.CorrectRows r) :
    let b := domainParams h r
    let l := completeLayers b
    let f := frame b
    curlRow f (l.three (jet2 f l)) (jet3 f l) 0 () = 0 :=
  ((rows_iff_field h r).mp rows).2.2.1 ()

end QSR.Integration.Ord.AxisField

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def FieldFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ FieldRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f

theorem radial_iff_field : RadialFailure Ω B p Ψ u ↔ FieldFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,rest⟩
    exact ⟨m,r,h,sec,(rows_iff_field h r).mp rows,rest⟩
  · rintro ⟨m,r,h,sec,rows,rest⟩
    exact ⟨m,r,h,sec,(rows_iff_field h r).mpr rows,rest⟩

theorem failure_iff_field (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) :
    (¬ ∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U) ↔ FieldFailure Ω B p Ψ u :=
  (failure_iff_radial ho he hq).trans radial_iff_field

theorem counterexample_iff_field : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ FieldFailure Ω B p ψ u := by
  rw [counterexample_iff_radial]
  simp only [radial_iff_field]

end QSR.Integration
