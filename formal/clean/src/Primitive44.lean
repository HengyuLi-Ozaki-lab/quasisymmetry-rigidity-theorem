import Source44
import PrimitiveBridge44

/-! On one physical mark the merged M-source is equivalent to the
primitive test. No angular source hypothesis is needed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem primitive_source_iff (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    MSource h r f ↔ PrimitiveTest h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have an : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have da : δ (fr h r).a = 0 := δ.map_algebraMap (m.a:ℂ)
  have db := f.primitive_dot_rate (fr h r).a an da (coeff h r).hk (measured_xy h r f mf).1
  have scale := (scales h r).2.2.2
  have cn := (multiplier_base h r).2
  rw [scale] at cn
  have qr : primitiveX h r = δ (Cubic.M (fr h r) (p h r)) + erest h r := by
    rw [primitiveX,erest,add_sub_assoc]
  rw [PrimitiveTest,scale]
  exact f.primitive_read (fr h r).a (unitU h r) (unitV h r) (dotScale h r)
    (Cubic.M (fr h r) (p h r)) (Cubic.Y (fr h r) (p h r))
    (Cubic.Y0 δ (fr h r) (g h r) (p h r)) (primitiveX h r) (erest h r)
    (scales h r).2.2.1 db cn (cubic_rows h rows).2.2 qr (measured_Y_cut h r f rows mf)
    (measured_radial_test h r f rows mf)

theorem primitive_of_source (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (ms : MSource h r f) : PrimitiveTest h r f :=
  (primitive_source_iff h r f rows mf).mp ms

end QSR.Integration.Ord.AxisField.Third
