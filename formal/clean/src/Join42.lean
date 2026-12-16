import Wedge42
import Rot42
import Force42

/-! Keep the magnetic curl term until the forced contribution is assembled. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2250000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem reduced_x_rate (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.Cut 2 (δ (primitiveX h r)/(fr h r).a +
      4*(dotScale h r/(k h)^2)*(Fiber.ii K*f.N*f.m^3)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have cf := coeff h r
  obtain ⟨hc,hb,ha,hx⟩ := vertical_factors h r f
  obtain ⟨w,t,p⟩ := wedge_vertical h r f rows mf
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have hm := layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide) (multiplier_base h r).1
  have Q := f.primitive_cut hm (measured_polar_tests h r f rows mf).2
  have forced := (Fiber.Cut.left hx Q).add (Fiber.Cut.left ha
    ((Fiber.Cut.left (sub_mem (one_mem (L h 1)) (pow_mem hc 2)) t).add
      (Fiber.Cut.left (mul_mem two hc) p)))
  obtain ⟨sx,sy⟩ := measured_slopes h r f rows mf
  have x2 : f.W 2 (Xlead h r 2) := (sx 1).rep
  have y2 : f.W 2 (Ylead h r 2) := (sy 1).rep
  have mag := Fiber.Cut.left (div_mem hb (pow_mem cf.km 2))
    ((Fiber.Cut.left (mul_mem two (add_mem (one_mem (L h 1)) (pow_mem hc 2))) w).add
      (Fiber.Cut.slope (x2.sub (Fiber.W.left hc y2))))
  have eq : (fr h r).a^2/(8*k h^8) = 2*(dotScale h r/(k h)^2) := by
    unfold dotScale
    field_simp (config := {maxDischargeDepth := 35}) [cf.hk]
    ring
  have z := (((Fiber.Cut.low (forced_x h r f rows mf)).add forced).sub
    (Fiber.Cut.low (rot0_lead h r f rows mf))).sub mag
  convert z using 1
  dsimp only
  rw [eq]
  ring

theorem measured_x_rate (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    XRateTest h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have cf := coeff h r
  have a : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have hm := layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide) (multiplier_base h r).1
  unfold XRateTest
  convert ((reduced_x_rate h r f rows mf).right cf.a).div hm using 1
  unfold multiplier Fiber.P3 unitU dotScale
  field_simp (config := {maxDischargeDepth := 40}) [cf.hk,a]
  ring

end QSR.Integration.Ord.AxisField.Third
