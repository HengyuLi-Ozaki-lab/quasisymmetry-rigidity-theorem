import LRateShape43

/-! On the vertical face the coefficient of the angular rate comes
from the alternating product. The radial summand is already in Cut 0. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2250000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem vertical_total (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let a := (fr h r).a
    f.Cut 0 (LRate.correction (coefficientsG h r) (leadingQ h r f) -
      Fiber.ii K*f.N*a^2/(4*k h^6)*f.m) := by
  intro a
  have cf := coeff h r
  have ha : a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  obtain ⟨xx,yy⟩ := measured_xy h r f mf
  have eq : leadingQ h r f =
      slotsG (k h) (j h) a (Xlead h r 1) (Ylead h r 1) f.s := rfl
  have co := LRate.algebra (k h) (j h) a (fr h r).b (δ (k h)) (δ (j h))
    ((fr h r).τ ()) (Xlead h r 1) (Ylead h r 1) f.s cf.hk ha
  dsimp only at co
  rw [←frameG_real,←eq,←xx,←yy] at co
  rw [co]
  obtain ⟨hx,hy,_⟩ := vertical_xy h r f rows mf
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have four : (4:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 4
  have c := div_mem (pow_mem cf.a 2) (mul_mem four (pow_mem cf.km 6))
  have t := mul_mem cf.jm (pow_mem cf.km 2)
  have anti := (Fiber.Cut.left f.xy_mem.2 hx).sub (Fiber.Cut.left f.xy_mem.1 hy)
  have rad := (Fiber.Cut.left f.xy_mem.1 hx).add (Fiber.Cut.left f.xy_mem.2 hy)
  have slope : f.Cut 0 (f.s*(f.x/2)) := .slope (.base (div_mem f.xy_mem.1 two))
  have z := Fiber.Cut.left c ((anti.sub (Fiber.Cut.left t rad)).add slope)
  convert z using 1
  unfold Fiber.N a
  ring

theorem total_rate (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let w := q h r
    let a := (fr h r).a
    f.Cut 0 (δ (2*k h*w.h () - w.u 1 ()/k h - k h*j h*w.v 0 ()) -
      Fiber.ii K*f.N*a^2/(4*k h^6)*f.m) := by
  have p := Fiber.Cut.low (f:=f) (Fiber.W.base (LRate.actual h r rows))
  have q := Fiber.Cut.low (f:=f) (Fiber.W.base (LRate.replace h r f rows mf))
  have z := (p.add q).add (vertical_total h r f rows mf)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at z
  exact z

end QSR.Integration.Ord.AxisField.Third
