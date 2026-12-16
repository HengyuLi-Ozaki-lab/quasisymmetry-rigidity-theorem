import Principal15

/-! Exact transfer of the analytic principal system to the fraction field.
The two lower-jet memberships remain explicit in this interface. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {A : Data}

theorem row_transfer (h : Ready u m) (n : ℕ) {p q r : R} {f g l : ℝ → ℝ}
    (hp : ∀ s, p.val s = (f s : ℂ)) (hq : ∀ s, q.val s = (g s : ℂ))
    (hr : ∀ s, r.val s = (l s : ℂ))
    (zero : ∀ s, f s*(deriv^[n] (J m) s).1 + g s*(deriv^[n] (J m) s).2 + l s = 0) :
    inc p * δ^[n] (inc (curvature h)) + inc q * δ^[n] (inc (shear h)) + inc r = 0 := by
  rw [iterate_inc,iterate_inc,← map_mul,← map_mul,← map_add,← map_add,← map_zero inc]
  apply congrArg inc
  apply Subtype.ext
  funext s
  change p.val s*(D^[n] (curvature h)).val s + q.val s*(D^[n] (shear h)).val s + r.val s = 0
  have e := zero s
  rw [pair_iter h n] at e
  unfold curvature shear
  rw [hp,hq,hr,iter_lift,iter_lift]
  simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_zero] using
    congrArg Complex.ofReal e

def LowerMembership (h : Ready u m) (A : Data) : Prop :=
  Tracks (L h 2) (fun s => A.lowR (low m s)) ∧ Tracks (L h 3) (fun s => A.lowH (jet m s))

theorem principal_of_rows (h : Ready u m) {r : Remaining} (idn : Identification m r A)
    (ord : ∃ s, Pivot.Ordinary m s)
    (eq : ∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0)
    (mem : LowerMembership h A) :
    Nonempty (Principal δ (inc (curvature h)) (inc (shear h))) := by
  obtain ⟨⟨p,hp,pe⟩,⟨q,hq,qe⟩,⟨c,hc,ce⟩,⟨e,he,ee⟩⟩ :=
    leading (A:=A) h (idn.a.symm ▸ m.a_ne)
  obtain ⟨⟨a,ha,ae⟩,⟨b,hb,be⟩⟩ := mem
  refine ⟨⟨inc p,inc q,inc c,inc e,inc a,inc b,hp,hq,hc,he,ha,hb,?_,?_,
    det_field h idn ord pe qe ce ee⟩⟩
  · exact row_transfer h 3 pe qe ae (fun s => (eq s).1)
  · exact row_transfer h 4 ce ee be (fun s => (eq s).2)

theorem physical_seven (h : Ready u m) {r : Remaining} (rows : m.CorrectRows r)
    (ord : ∃ s, Pivot.Ordinary m s)
    (mem : LowerMembership h (Lead.system m.a m.b m.lam r)) :
    intrinsic h = L h 3 ∧ ∃ b : Bool, intrinsic h =
      Principal.chart δ (inc (curvature h)) (inc (shear h)) b := by
  obtain ⟨a⟩ := principal_of_rows h (Lead.identify h r) ord (Lead.necessary h rows) mem
  exact ⟨a.full,a.seven⟩

end QSR.Integration.Ord.AxisField
