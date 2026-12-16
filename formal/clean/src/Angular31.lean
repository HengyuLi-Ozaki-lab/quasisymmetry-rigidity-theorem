import RateAngular31

/-! The two true axis equations imply a cubic weight bound for the
angular rate when their lower terms have cubic weight. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1950000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (inc (curvature h)) (inc (shear h)))

theorem measured_ordinary (mf : MeasuredFiber h f) : ∃ s, Pivot.Ordinary m s := by
  by_contra! none
  obtain ⟨p,q,ep,eq,hp,hq⟩ := mf.1
  have zp : p = 0 := by
    apply Subtype.ext
    funext s
    change p.val s = 0
    rw [hp,show Pivot.P m s=0 from not_ne_iff.mp (fun nz => none s (.inl nz)),Complex.ofReal_zero]
  have zq : q = 0 := by
    apply Subtype.ext
    funext s
    change q.val s = 0
    rw [hq,show Pivot.Q m s=0 from not_ne_iff.mp (fun nz => none s (.inr nz)),Complex.ofReal_zero]
  exact f.N_ne (by simp [Fiber.N,Fiber.x,Fiber.y,ep,eq,zp,zq])

theorem angular_bound (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (r1 : ∃ a : R, f.W 3 (inc a) ∧
      ∀ s, a.val s = (Lead.rOne (Lead.firstModel (Lead.par m r) r) (jet m s) 0 : ℂ))
    (lowH : ∃ b : R, f.W 3 (inc b) ∧
      ∀ s, b.val s = (Lead.lowerH (Lead.par m r) r (jet m s) : ℂ)) :
    f.W 3 (δ^[4] (inc (curvature h))) ∧ f.W 3 (δ^[4] (inc (shear h))) ∧
    f.W 3 (δ f.ell) := by
  let A := Lead.system m.a m.b m.lam r
  have idn : Identification m r A := Lead.identify h r
  have eq : ∀ s, A.rowR (jet m s)=0 ∧ A.rowH (jet m s) (top m s)=0 :=
    Lead.necessary h ((rows_iff_field h r).mpr rows)
  have ha : A.a ≠ 0 := m.a_ne
  obtain ⟨⟨p,hp,pe⟩,⟨q,hq,qe⟩,⟨c,hc,ce⟩,⟨e,he,ee⟩⟩ := leading (A:=A) h ha
  have det := det_field h idn (measured_ordinary h f mf) pe qe ce ee
  have e0 := funext fun s => (Lead.actual Lead.canonical r h s).symm.trans (eq s).1
  obtain ⟨a,wa,ea⟩ := r1
  have er := row_transfer h 4 pe qe ea (by
    intro s
    have dr := (Lead.first_rate Lead.nullSecond r h s).deriv.symm
    rw [e0,deriv_const] at dr
    simp only [Lead.rOne,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add]
    exact dr)
  obtain ⟨b,wb,eb⟩ := lowH
  have same : A.lowH = Lead.lowerH (Lead.par m r) r := by
    change (Lead.canonical m.a m.b m.lam r).rem = _
    simp only [Lead.canonical,dif_neg m.a_ne]
    rfl
  have eh := row_transfer h 4 ce ee eb (by
    intro s
    have t := (eq s).2
    rw [Data.rowH,same] at t
    exact t)
  obtain ⟨hk,hj⟩ := f.angular_system hp hq hc he det wa wb er eh
  have ds : f.W 1 (δ f.s) := measured_weight h idn (fun s => (eq s).1) mf
  exact ⟨hk,hj,f.angular_from_fourth (fun hx => Third.rate1 h f ds hx) hk hj⟩

end QSR.Integration.Ord.AxisField
