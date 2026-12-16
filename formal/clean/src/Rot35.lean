import Thin35
import QuadraticRot35

/-! The physical curl source, with the full numerator division included. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet LowerWeight
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1800000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem rot_alt (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.W 2 ((g h r).rot 1 ()-4*qa h r) ∧ f.W 2 ((g h r).rot 2 ()-2*qb h r) := by
  have ht : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have hf : (4:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 4
  have wa : f.W 2 (alt h r 0-qa h r) := error_alt h r f rows mf 0 (by decide)
  have wb : f.W 2 (alt h r 1-qb h r) := error_alt h r f rows mf 1 (by decide)
  obtain ⟨x,y⟩ := middle_only h r f rows mf
  constructor
  · simpa only [mul_sub,sub_add_sub_cancel] using x.add (Fiber.W.left hf wa)
  · simpa only [mul_sub,sub_add_sub_cancel] using y.add (Fiber.W.left ht wb)

theorem rot_source (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let X := Xlead h r
    let Z := Ylead h r
    f.W 2 ((g h r).rot 2 () - areaScale h r*(X 1*Z 2 - Z 1*X 2)) ∧
    f.W 2 ((g h r).rot 1 ()/2 - j h*(g h r).rot 2 () + dotScale h r*f.s*Z 2/2) := by
  intro X Z
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have a := coeff h r
  obtain ⟨x,y⟩ := rot_alt h r f rows mf
  obtain ⟨u,v⟩ := quadratic_rot h r f rows mf
  constructor
  · simpa only [sub_add_sub_cancel] using y.add u
  · have w := ((x.sub (Fiber.W.left (mul_mem two a.jm) y)).add v).div two
    convert w using 1
    dsimp only [Z]
    ring

end QSR.Integration.Ord.AxisField.Third
