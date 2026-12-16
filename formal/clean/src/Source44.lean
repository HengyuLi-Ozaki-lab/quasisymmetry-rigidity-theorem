import Assembly43

/-! The two contracted subleading coefficients of the measured cubic chart. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def YSource : Prop :=
  let A := f.x*δ f.y-f.y*δ f.x
  let G := areaScale h r
  let Y := Cubic.Y (fr h r) (p h r)
  let Y0 := Cubic.Y0 δ (fr h r) (g h r) (p h r)
  f.Cut 1 (δ (Y - G*δ A) + Y0 - G*δ (δ A) -
    (-2*G*((4*f.N*unitU h r-unitV h r)*f.y-8*f.N*unitU h r))*f.m^2)

def MSource : Prop :=
  let M := Cubic.M (fr h r) (p h r)
  let Y := Cubic.Y (fr h r) (p h r)
  let Y0 := Cubic.Y0 δ (fr h r) (g h r) (p h r)
  let B := dotScale h r
  let V := (δ f.x)^2+(δ f.y)^2
  let P := δ f.x*δ (δ f.x)+δ f.y*δ (δ f.y)
  f.Cut 1 (δ (M-j h*Y-B*V) + erest h r - j h*Y0 - 6*B*P -
    B*f.N*(4*unitU h r*f.x+14*(fr h r).a*j h)*f.m^2)

theorem area_first_cut (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.Cut 1 (δ (f.x*δ f.y-f.y*δ f.x)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  obtain ⟨_,_,xx,yy,_⟩ := f.cartesian_cut ds (measured_polar_tests h r f rows mf).1
  rw [f.area_second]
  convert (Fiber.Cut.left f.xy_mem.1 yy).sub (Fiber.Cut.left f.xy_mem.2 xx) using 1
  ring

theorem measured_Y_cut (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.Cut 1 (Cubic.Y (fr h r) (p h r)) := by
  have t := ((split_iff_jet h r f rows mf).mpr (measured_jet h r f rows mf)).1
  have sc := layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide) (scales h r).1
  simpa only [sub_add_cancel] using
    (Fiber.Cut.low t).add (Fiber.Cut.left sc (area_first_cut h r f rows mf))

end QSR.Integration.Ord.AxisField.Third
