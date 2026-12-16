import Assembly26

/-! The actual scalar row gives a primitive in the global analytic ring.
The principal part is computed before passing to its fraction field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {r : Remaining}

include h in
theorem total_rate
    (eq : ∀ s, (Lead.system m.a m.b m.lam r).rowR (jet m s) = 0) (s : ℝ) :
    HasDerivAt (fun t => Lead.total (Lead.par m r) (low m t))
      (-Lead.remainder (Lead.par m r) (low m s)) s := by
  have hk : Lead.k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  have a := Lead.rate h s (Lead.sm_total (c := Lead.par m r) m.a_ne hk)
  have hs : s ∈ m.interval := by simp [Mark.interval,h.full]
  have e := (Lead.scalar_derivative r h ⟨s,hs⟩).symm.trans
    ((Lead.first Lead.canonical r h ⟨s,hs⟩).symm.trans (eq s))
  exact a.congr_deriv (eq_neg_of_add_eq_zero_right e)

theorem measured_total_lift (idn : Identification m r (Lead.system m.a m.b m.lam r))
    {f : Fiber δ (inc (curvature h)) (inc (shear h))}
    (mf : MeasuredFiber h f)
    (red : Tracks (L h 1) (fun s => Lead.reduced (Lead.par m r) (low m s))) :
    ∃ t : R, inc t - (f.p * δ (δ (inc (curvature h))) + f.q * δ (δ (inc (shear h)))) ∈ L h 1 ∧
      ∀ s, t.val s = (Lead.total (Lead.par m r) (low m s) : ℂ) := by
  obtain ⟨b,hb,bv⟩ := red
  obtain ⟨p,q,ep,eq,hp,hq⟩ := mf.1
  refine ⟨b + (p * D (D (curvature h)) + q * D (D (shear h))),?_,?_⟩
  · rw [map_add,map_add,map_mul,map_mul,ep,eq,δ_inc,δ_inc,δ_inc,δ_inc,add_sub_cancel_right]
    exact hb
  intro s
  have dk : (D (D (curvature h))).val s = (Lead.i (low m s) : ℂ) := by
    have dt : deriv (deriv (J m)) = fun t =>
        (deriv (deriv (Pivot.k m)) t,deriv (deriv (S m)) t) := pair_iter h 2
    simp only [Lead.i,low,dt]
    exact congrFun (iter_lift 2 (fun t => (h.analytic t).2.1)) s
  have dj : (D (D (shear h))).val s = (Lead.f (low m s) : ℂ) := by
    have dt : deriv (deriv (J m)) = fun t =>
        (deriv (deriv (Pivot.k m)) t,deriv (deriv (S m)) t) := pair_iter h 2
    simp only [Lead.f,low,dt]
    exact congrFun (iter_lift 2 (fun t => (h.analytic t).2.2.2.2)) s
  have pp : p.val s = (Lead.P (Lead.par m r) (low m s) : ℂ) :=
    (hp s).trans (congrArg Complex.ofReal (symbols h idn s).1.symm)
  have qq : q.val s = (Lead.Q (Lead.par m r) (low m s) : ℂ) :=
    (hq s).trans (congrArg Complex.ofReal (symbols h idn s).2.1.symm)
  change b.val s + (p.val s * (D (D (curvature h))).val s +
    q.val s * (D (D (shear h))).val s) = _
  rw [bv,pp,qq,dk,dj,Lead.principal (Lead.par m r) (low m s) m.a_ne (Pivot.positive h s).ne']
  simp only [Complex.ofReal_add,Complex.ofReal_mul,add_assoc]

theorem measured_total (idn : Identification m r (Lead.system m.a m.b m.lam r))
    (eq : ∀ s, (Lead.system m.a m.b m.lam r).rowR (jet m s) = 0)
    {f : Fiber δ (inc (curvature h)) (inc (shear h))}
    (mf : MeasuredFiber h f)
    (red : Tracks (L h 1) (fun s => Lead.reduced (Lead.par m r) (low m s))) :
    ∃ z : K, z - (f.p * δ (δ (inc (curvature h))) + f.q * δ (δ (inc (shear h)))) ∈ L h 1 ∧
      ∀ a : R, (∀ s, a.val s = (Lead.remainder (Lead.par m r) (low m s) : ℂ)) → δ z = -inc a := by
  obtain ⟨t,ht,te⟩ := measured_total_lift h idn mf red
  refine ⟨inc t,ht,fun a ae => ?_⟩
  rw [δ_inc,←map_neg]
  apply congrArg inc
  apply Subtype.ext
  funext s
  change deriv t.val s = -a.val s
  rw [funext te,ae,← Complex.ofReal_neg]
  exact (total_rate h eq s).ofReal_comp.deriv

end QSR.Integration.Ord.AxisField
