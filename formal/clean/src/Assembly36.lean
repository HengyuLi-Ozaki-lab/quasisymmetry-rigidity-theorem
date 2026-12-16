import Join36

/-! Both trace corrections on measured rows, before evaluating the
leading terms in the differentiated tangent traces themselves. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2000000

private theorem reduceM {k : K} (hk : k ≠ 0) (j s X Z b p q v0 v1 v2 : K) :
    let c := j*k^2
    let V := X^2+Z^2
    (p-j*q) - b*(V-s*Z) =
    ((p+k^2*v0-k^2*j*v1/2) - j*(q+k^2*v1/2-k^2*j*v2)) -
    k^2*(v0-b*(s*(c*X+Z)-(1+c^2)*V)/k^2) +
    k^2*j*(v1-b*(s*X-2*c*V)) - k^2*j^2*(v2 - -(b*k^2)*V) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  dsimp only
  field_simp (config := {maxDischargeDepth := 40})
  ring

private theorem reduceY (k j s X Z b q v1 v2 : K) :
    let c := j*k^2
    let V := X^2+Z^2
    q + 2*k^2*b*s*X/4 =
      (q+k^2*v1/2-k^2*j*v2) - k^2*(v1-b*(s*X-2*c*V))/2 + k^2*j*(v2 - -(b*k^2)*V) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  dsimp only
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem scale_ratio : areaScale h r = 2*k h^2*dotScale h r := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hk := (coeff h r).hk
  unfold areaScale dotScale
  field_simp (config := {maxDischargeDepth := 40})
  ring

theorem trace_corrections (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let X := Xlead h r 1
    let Z := Ylead h r 1
    let M := Cubic.M (fr h r) (p h r)
    let Y := Cubic.Y (fr h r) (p h r)
    f.W 1 (Y - δ (GY h r) + areaScale h r*f.s*X/4) ∧
    f.W 1 (M - δ (GM h r) - j h*(Y-δ (GY h r)) - dotScale h r*(X^2+Z^2-f.s*Z)) := by
  intro X Z M Y
  let v := fun i => (g h r).vol i ()
  obtain ⟨a,b⟩ := corrected_pairs h r f rows mf
  obtain ⟨e0,e1,e2⟩ := volume_scale h r f rows mf
  have cf := coeff h r
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have kk := pow_mem cf.km 2
  have kj := mul_mem kk cf.jm
  constructor
  · rw [scale_ratio h r,reduceY _ _ _ _ Z _ _ (v 1) (v 2)]
    exact (b.sub ((Fiber.W.left kk e1).div two)).add (Fiber.W.left kj e2)
  · rw [reduceM cf.hk _ _ _ _ _ _ _ (v 0) (v 1) (v 2)]
    exact (((a.sub (Fiber.W.left cf.jm b)).sub (Fiber.W.left kk e0)).add
      (Fiber.W.left kj e1)).sub (Fiber.W.left (mul_mem kk (pow_mem cf.jm 2)) e2)

end QSR.Integration.Ord.AxisField.Third
