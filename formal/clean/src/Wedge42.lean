import Assembly41

/-! Wedge and dot contractions restricted to the angular direction.
The acceleration symbols used below come from the measured pivots. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem wedge_vertical (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let X := Xlead h r
    let Z := Ylead h r
    let a := Fiber.ii K*f.N*f.m^3
    f.Cut 2 (X 1*Z 2-Z 1*X 2-a) ∧ f.Cut 2 (f.x*Z 3-f.y*X 3+a) ∧
      f.Cut 2 (f.x*X 3+f.y*Z 3) := by
  obtain ⟨dx,dy,xx,yy,xxx,yyy⟩ := vertical_xy h r f rows mf
  obtain ⟨x,y⟩ := f.xy_mem
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  have mx : f.W 2 (Xlead h r 2) := (hx 1).rep
  have my : f.W 2 (Ylead h r 2) := (hy 1).rep
  have I := Fiber.ii_mem (L h 1)
  have vx := (dx.mul my).add ((Fiber.Cut.left (mul_mem I y) yy).mul Fiber.W.turn)
  have vy := (dy.mul mx).add ((Fiber.Cut.left (mul_mem (neg_mem I) x) xx).mul Fiber.W.turn)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · convert vx.sub vy using 1
    unfold Fiber.N
    ring
  · convert (Fiber.Cut.left x yyy).sub (Fiber.Cut.left y xxx) using 1
    unfold Fiber.N
    ring
  · convert (Fiber.Cut.left x xxx).add (Fiber.Cut.left y yyy) using 1
    ring

theorem vertical_factors :
    tilt h ∈ L h 1 ∧ dotScale h r ∈ L h 1 ∧
    (fr h r).a^2/(8*k h^8) ∈ L h 1 ∧ f.x/(2*k h^2) ∈ L h 1 := by
  have b := coeff h r
  have k2 := pow_mem b.km 2
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have eight : (8:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 8
  exact ⟨mul_mem b.jm k2,layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide) (scales h r).2.2.1,
    div_mem (pow_mem b.a 2) (mul_mem eight (pow_mem b.km 8)),
    div_mem f.xy_mem.1 (mul_mem two k2)⟩

end QSR.Integration.Ord.AxisField.Third
