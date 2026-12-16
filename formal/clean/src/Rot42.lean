import Assembly40

/-! The first curl slot on the measured mark. Both the raw convolution
and its leading representative retain the pure binormal coefficient. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged LowerWeight
open private altTop alt_symbol scale_eq from QuadraticRot35
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000

private theorem curl_zero {F : Type} [Field F] [CharZero F] (M R : Series (Vec F)) :
    let V := restrict 3 R
    conv dot (dX M) (dY V) 2 0 - conv dot (dY M) (dX V) 2 0 =
      2*(dot (M 2 0) (R 2 1)-dot (M 2 1) (R 2 0)) +
      (3*dot (M 3 0) (R 1 1) - dot (M 3 1) (R 1 0)) := by
  dsimp only
  norm_num [conv,Finset.sum_range_succ,dX,dY,scale,restrict,dot]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem rot0_source (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.W 2 ((g h r).rot 0 () -
      2*alt2 ((q h r).u 0 ()) ((q h r).h ()) ((q h r).u 1 ()) ((q h r).v 0 ())) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let c := domainParams h r
  let A := DField h r
  let Q := P h r ()
  let V := restrict 3 Q
  have cf := coeff h r
  have a := quadratic h r f
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have w : ∀ i, VecW f 2 (A 3 i) := field h r f cf a ds 3
  have tar := base_mem h (domain_data h r).target 2 0
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have three : (3:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 3
  have middle : f.W 2 ((g h r).rot 0 () -
      2*(dot (A 2 0) (Q 2 1)-dot (A 2 1) (Q 2 0))) := by
    change f.W 2 (conv dot (dX A) (dY V) 2 0 - conv dot (dY A) (dX V) 2 0 -
      curlTarget c 2 0 - 2*(dot (A 2 0) (Q 2 1)-dot (A 2 1) (Q 2 0)))
    have e := curl_zero A Q
    dsimp only at e
    unfold V
    rw [e,sub_right_comm,add_sub_cancel_left]
    exact ((Fiber.W.left three ((w 0).inner (one h r f cf 1))).sub
      ((w 1).inner (one h r f cf 0))).sub (.of_mem tar)
  have pair : f.W 2 ((dot (A 2 0) (Q 2 1)-dot (A 2 1) (Q 2 0)) -
      (thin (Q 2 0) (Q 2 1)-thin (Q 2 1) (Q 2 0))) := by
    rw [sub_sub_sub_comm]
    exact (error_pair h r f rows mf 0 1 (by decide) (by decide)).sub
      (error_pair h r f rows mf 1 0 (by decide) (by decide))
  have result := middle.add (Fiber.W.left two pair)
  rw [mul_sub 2 (_-_) (_-_),sub_add_sub_cancel] at result
  exact result

private theorem rot0_principal :
    let X := Xlead h r
    let Z := Ylead h r
    2*altTop (QU0 h r) (QH h r f) (QU1 h r) (QV0 h r) =
      dotScale h r/(k h)^2 * (2*(1+tilt h^2)*(X 1*Z 2-Z 1*X 2)+f.s*(X 2-tilt h*Z 2)) := by
  dsimp only
  have sc : dotScale h r/(k h)^2 = 4*(amp h r)^2*(k h)^2 := by
    rw [(scale_eq h r).2]
    apply (div_eq_iff (pow_ne_zero 2 (coeff h r).hk)).mpr
    ring
  rw [sc]
  simp only [altTop,QU0,QH,QU1,QV0,if_neg (show (1:ℕ) ≠ 0 by decide),ite_true,add_zero,
    show (0:ℕ)+1=1 from rfl,show (1:ℕ)+1=2 from rfl]
  ring

theorem rot0_lead (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let X := Xlead h r
    let Z := Ylead h r
    f.W 2 ((g h r).rot 0 () - dotScale h r/(k h)^2 *
      (2*(1+tilt h^2)*(X 1*Z 2-Z 1*X 2)+f.s*(X 2-tilt h*Z 2))) := by
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have c := quad_seq h r f rows mf
  have e := Fiber.Sym.left two (alt_symbol h f c.u0 c.pure c.u1 c.v0)
  have s := (rot0_source h r f rows mf).add (e.congr (rot0_principal h r f)).error
  rw [sub_add_sub_cancel] at s
  exact s

end QSR.Integration.Ord.AxisField.Third
