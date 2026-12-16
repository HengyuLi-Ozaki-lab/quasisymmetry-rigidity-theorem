import PinArclength

/-! The permanent branch in original arclength. Energy is frozen before
differentiating the shear for the second time. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm
open QSR.Target QSR.LocalJet

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem low_eq (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (s : ℝ) :
    low m s = data (par m r) (Pivot.k m s) (deriv (Pivot.k m) s) := by
  have ha := m.a_ne
  have hk (t : ℝ) : Pivot.k m t ≠ 0 := (Pivot.positive h t).ne'
  have dK (t : ℝ) : HasDerivAt (Pivot.k m) (deriv (Pivot.k m) t) t :=
    (show DifferentiableAt ℝ (Pivot.k m) t from
      (h.analytic t).2.1.differentiableAt).hasDerivAt
  have shear : S m = fun t => deriv (Pivot.k m) t / (m.a * Pivot.k m t) := by
    funext t
    apply (eq_div_iff (mul_ne_zero ha (hk t))).mpr
    rw [(Pivot.forced h (pin.singular t)).1,show Pivot.W m t = m.a * S m t from rfl]
    ring
  have dS : deriv (S m) = fun t => 2*m.a/(Pivot.k m t)^4 -
      Pivot.energy m 0 / (m.a*(Pivot.k m t)^2) := by
    funext t
    have ds := (pin.pinney t).div ((dK t).const_mul m.a) (mul_ne_zero ha (hk t))
    rw [shear,ds.deriv,← Pivot.conserved h pin.singular t]
    unfold Pivot.energy
    have hn := hk t
    field_simp
    ring
  have ds₂ := ((hasDerivAt_const s (2*m.a)).div ((dK s).pow 4) (pow_ne_zero _ (hk s))).sub
    ((hasDerivAt_const s (Pivot.energy m 0)).div (((dK s).pow 2).const_mul m.a)
      (mul_ne_zero ha (pow_ne_zero _ (hk s))))
  have dJ : deriv (J m) = fun t => (deriv (Pivot.k m) t,deriv (S m) t) :=
    funext (first_pair h)
  have d₂J := (pin.pinney s).prodMk (show HasDerivAt (deriv (S m)) _ s by
    rw [dS]
    exact ds₂)
  rw [low,dJ,d₂J.deriv,dS,← Pivot.conserved h pin.singular s]
  simp only [J,shear,data,acc,en,par,Pivot.energy,Prod.mk.injEq,true_and]
  have hn := hk s
  field_simp
  ring

end QSR.Integration.Ord.Lead.Perm
