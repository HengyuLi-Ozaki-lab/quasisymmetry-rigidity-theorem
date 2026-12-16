import Assembly33

/-! Exact quadratic volume constraints and the pure binormal offset on a
measured fibre. The real principal primitive is transported through the
same coordinate representatives as the quadratic position. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open private volume_two vol_base from Rates30
open private read_quad from Quad30
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1700000

private theorem real_binormal (c : Lead.Coeff) (y : Low)
    (ha : c.a ≠ 0) (hk : Lead.k y ≠ 0) :
    2*Lead.k y*Lead.middle c y - Lead.pos_u c y 1 / Lead.k y -
      Lead.k y*Lead.j y*Lead.pos_v c y 0 = Lead.total c y := by
  change 2*Lead.k y*Lead.middle c y - Lead.u₁ c y / Lead.k y -
    Lead.k y*Lead.j y*Lead.v₀ c y = _
  unfold Lead.total Lead.rho Lead.middle Lead.pre
  field_simp
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem binormal_offsets (mf : MeasuredFiber h f) :
    let w := q h r
    w.v 0 () = -(k h)^2*(2*w.u 0 ()-j h*w.u 1 ()) ∧
    w.v 1 () = -(k h)^2*(w.u 1 ()-j h*2*w.u 2 ())/2 ∧
    2*k h*w.h () - w.u 1 ()/k h - k h*j h*w.v 0 () -
      (f.p*δ (δ (k h))+f.q*δ (δ (j h))) ∈ L h 1 := by
  intro w
  have z := volume_two (fr h r) _ (vol_base h r)
  refine ⟨z.1,z.2,?_⟩
  let T := realBridge h
  have pos : T.PosRel (Lead.qpos m r) (q h r) := (domain_data h r).pos2
  have kr : T.rel (m.params r).k (k h) := (domain_data h r).k
  have jr : T.rel (m.params r).S (j h) := (domain_data h r).S
  have rel := T.sub (T.sub (T.mul (T.mul T.two kr) pos.h)
      (T.div (pos.u 1) kr (fun s => (m.k_pos r s).ne')))
    (T.mul (T.mul kr jr) (pos.v 0))
  have red := (weight_low h (Lead.par m r) m.a_ne f f.first_weight).1
  have lift := measured_total_lift h (Lead.identify h r) mf red
  refine read_quad h (P := fun z => z - (f.p*δ (δ (k h))+f.q*δ (δ (j h))) ∈ L h 1)
    rel lift ?_
  intro s
  rw [Lead.qh r h]
  simp only [Lead.qeq,Lead.position_v r h,Lead.position_u r h]
  exact real_binormal (Lead.par m r) (low m s) m.a_ne (Pivot.positive h s).ne'

end QSR.Integration.Ord.AxisField.Third
