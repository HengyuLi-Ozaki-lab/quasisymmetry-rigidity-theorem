import Assembly32

/-! The standard slopes of the two measured coordinates follow from
their representatives in R. The chosen decomposition in a Fiber need
not have those slopes. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem measured_xy (mf : MeasuredFiber h f) :
    f.x = (4*k h/(fr h r).a)*δ (k h) + (-4*(k h)^2*j h) ∧
    f.y = (2*(k h)^4/(fr h r).a)*δ (j h) +
      (2*(k h)^4*((fr h r).b/(fr h r).a+(j h)^2)-2) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let A := Lead.system m.a m.b m.lam r
  have idn : Identification m r A := Lead.identify h r
  have ha : A.a ≠ 0 := m.a_ne
  obtain ⟨p,q,ep,eq,hp,hq⟩ := mf.1
  have pe (s : ℝ) : p.val s = ↑(A.p (low m s)) :=
    (hp s).trans (congrArg Complex.ofReal (symbols h idn s).1.symm)
  have qe (s : ℝ) : q.val s = ↑(A.q (low m s)) :=
    (hq s).trans (congrArg Complex.ofReal (symbols h idn s).2.1.symm)
  have hor := congrArg inc (fiber_horizontal h ha pe)
  have ver := congrArg inc (fiber_vertical h ha qe)
  simp only [map_sub,map_add,map_mul,map_neg,map_pow,inc.commutes,map_ofNat,
    ← δ_inc,map_inv₀] at hor ver
  change (k h)^3 * inc p =
    (4*k h*(fr h r).a⁻¹*δ (k h) + -(4*(k h)^2*j h))*2 at hor
  change inc q = (2*(k h)^4*(fr h r).a⁻¹)*δ (j h) +
    (2*(k h)^4*(fr h r).a⁻¹*(fr h r).b + 2*(k h)^4*(j h)^2-2) at ver
  constructor
  · rw [Fiber.x,ep,hor,mul_div_cancel_right₀ _ two_ne_zero,div_eq_mul_inv]
    ring
  · rw [Fiber.y,eq,ver,div_eq_mul_inv,div_eq_mul_inv]
    ring

end QSR.Integration.Ord.AxisField.Third
