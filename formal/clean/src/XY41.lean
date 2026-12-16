import CutOps41

/-! The first three Cartesian derivatives modulo the vertical error.
The lower-order symbols are replaced only after differentiating. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open private companion_rate rate_components from Cartesian32
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
    {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j)

private theorem first_cut :
    f.Cut 0 (d f.x - ii F*f.y*f.m) ∧ f.Cut 0 (d f.y - (-ii F*f.x)*f.m) := by
  have eq : d f.x + ii F * d f.y = f.m * (f.x + ii F*f.y) := rate_components f
  have second := companion_rate f
  rw [f.factor] at second
  have sx : d f.x - ii F*f.y*f.m = f.s*(2*f.z)⁻¹ := by
    rw [←div_eq_mul_inv]
    apply (eq_div_iff (mul_ne_zero two_ne_zero f.z_ne)).mpr
    linear_combination f.z*eq - second
  have sy : d f.y - (-ii F*f.x)*f.m = ii F*(d f.x-ii F*f.y*f.m) := by
    linear_combination -(ii F)*eq + d f.y * ii_square F
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  rw [sy,sx]
  have v : f.Cut 0 (f.s*(2*f.z)⁻¹) := .slope (.base (inv_mem (mul_mem two f.Nz_mem.2)))
  exact ⟨v,Cut.left (ii_mem _) v⟩

omit [CharZero F] in
private theorem propagate {x y A B : F} (ds : f.W 1 (d f.s))
    (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N)) (ax : x ∈ layer d k j 1)
    (ay : y ∈ layer d k j 1) (ma : A ∈ layer d k j 1) (da : d A = 0) (ab : A*B = 1)
    (hx : f.Cut 0 (d x-A*y*f.m)) (hy : f.Cut 0 (d y-B*x*f.m)) :
    f.Cut 1 (d (d x)-x*f.m^2) ∧ f.Cut 2 (d (d (d x))-A*y*f.m^3) := by
  have mid : f.Cut 1 (d (d x)-x*f.m^2) := by
    have step := ((hx.rate ds hr).add (Cut.left ma (hy.mul W.turn))).add
      (Cut.angle (W.base (mul_mem ma ay)))
    refine (show d (d x)-x*f.m^2 = _ from ?_).symm ▸ step
    simp only [map_sub,Derivation.leibniz,smul_eq_mul,da,ell]
    linear_combination x*f.m^2*ab
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  refine ⟨mid,?_⟩
  have step := ((mid.rate ds hr).add (hx.mul (W.turn.mul W.turn))).add
    (Cut.angle (W.left (mul_mem two ax) W.turn))
  refine (show d (d (d x))-A*y*f.m^3 = _ from ?_).symm ▸ step
  simp only [map_sub,pow_two,Derivation.leibniz,smul_eq_mul,ell]
  ring

theorem cartesian_cut (ds : f.W 1 (d f.s)) (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N)) :
    let I := ii F
    f.Cut 0 (d f.x-I*f.y*f.m) ∧ f.Cut 0 (d f.y-(-I*f.x)*f.m) ∧
    f.Cut 1 (d (d f.x)-f.x*f.m^2) ∧ f.Cut 1 (d (d f.y)-f.y*f.m^2) ∧
    f.Cut 2 (d (d (d f.x))-I*f.y*f.m^3) ∧ f.Cut 2 (d (d (d f.y))-(-I*f.x)*f.m^3) := by
  have e : ii F*(-ii F) = 1 := by rw [mul_neg,ii_square,neg_neg]
  have a : d (ii F) = 0 := d.map_algebraMap _
  have b : d (-ii F) = 0 := by rw [map_neg,a,neg_zero]
  obtain ⟨x,y⟩ := f.first_cut
  obtain ⟨xx,xxx⟩ := f.propagate ds hr f.xy_mem.1 f.xy_mem.2 (ii_mem _) a e x y
  obtain ⟨yy,yyy⟩ := f.propagate ds hr f.xy_mem.2 f.xy_mem.1 (neg_mem (ii_mem _)) b
    ((mul_comm _ _).trans e) y x
  exact ⟨x,y,xx,yy,xxx,yyy⟩

end QSR.Integration.Ord.AxisField.Fiber

namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem vertical_xy (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let I := Fiber.ii K
    f.Cut 0 (Xlead h r 1-I*f.y*f.m) ∧ f.Cut 0 (Ylead h r 1-(-I*f.x)*f.m) ∧
    f.Cut 1 (Xlead h r 2-f.x*f.m^2) ∧ f.Cut 1 (Ylead h r 2-f.y*f.m^2) ∧
    f.Cut 2 (Xlead h r 3-I*f.y*f.m^3) ∧ f.Cut 2 (Ylead h r 3-(-I*f.x)*f.m^3) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have hr := (measured_polar_tests h r f rows mf).1
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  obtain ⟨x,y,xx,yy,xxx,yyy⟩ := f.cartesian_cut ds hr
  have transfer {n : ℕ} {a b w : K} (rep : f.Sym n a b) (e : f.Cut n (a-w)) :
      f.Cut n (b-w) := by
    simpa only [sub_sub_sub_cancel_left] using e.sub (Fiber.Cut.low rep.error)
  exact ⟨transfer (hx 0) x, transfer (hy 0) y, transfer (hx 1) xx, transfer (hy 1) yy,
    transfer (hx 2) xxx, transfer (hy 2) yyy⟩

end QSR.Integration.Ord.AxisField.Third
