import Primitive31

/-! The X equation cancels the fourth weight in the derivative of a
third-weight primitive. This is an equality before any reduction. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2000000
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem primitive_identity {F : Type} [Field F] [Algebra ℂ F]
    (d : Derivation ℂ F F) (k j a M E U V X : F) (hk : k ≠ 0) (ha : a ≠ 0)
    (da : d a = 0) (row : (d (d M)+d E)/a + X = 0) :
    d (d M+E-a*(U/k+k*j*V)) =
      a * (U*d k/k^2 - (d k*j+k*d j)*V - (X + d U/k + k*j*d V)) := by
  have r := (div_eq_iff ha).mp (eq_neg_of_add_eq_zero_left row)
  rw [map_sub,Derivation.map_add,r,Derivation.leibniz,da,smul_zero,add_zero,
    Derivation.map_add,deriv_div d _ _ hk]
  simp only [Derivation.leibniz,smul_eq_mul]
  field_simp (config := {maxDischargeDepth := 24})
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem primitive_rate (cf : Coeff h r) (rows : CubicRows h r)
    (U : f.W 3 ((p h r).u 1 ())) (V : f.W 3 ((p h r).v 0 ()))
    (X : f.W 3 (Cubic.X0 δ (fr h r) (g h r) (p h r) +
      δ ((p h r).u 1 ())/k h + k h*j h*δ ((p h r).v 0 ()))) :
    f.W 3 (δ (primitiveX h r)) := by
  have a : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have da : δ (fr h r).a = 0 := δ.map_algebraMap (m.a:ℂ)
  have e := primitive_identity δ (k h) (j h) (fr h r).a
    (Cubic.M (fr h r) (p h r)) (Cubic.E δ (fr h r) (g h r) (p h r))
    ((p h r).u 1 ()) ((p h r).v 0 ()) (Cubic.X0 δ (fr h r) (g h r) (p h r)) cf.hk a da rows.2.1
  rw [primitiveX,e]
  have kj := add_mem (mul_mem cf.dk cf.jm) (mul_mem cf.km cf.dj)
  exact Fiber.W.left cf.a ((((U.right cf.dk).div (pow_mem cf.km 2)).sub
    (Fiber.W.left kj V)).sub X)

end QSR.Integration.Ord.AxisField.Third
