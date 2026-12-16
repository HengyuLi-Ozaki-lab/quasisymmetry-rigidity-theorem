import YBridge50

/-! The middle coefficient uses the undifferentiated cubic tangential,
longitudinal and area slots. The derivative of the tangential slot in
the cubic normal solve has cancelled. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

noncomputable def middleY :=
  let l := fun i => (g h r).lng i ()
  let v := fun i => (g h r).vol i ()
  let t := fun i => (p h r).t i ()
  let a := (fr h r).a
  let b := (fr h r).b
  let z₁ := sh1 a b (t 0) (t 1) (t 2) (t 3) (l 1)
  let z₂ := sh2 a b (t 0) (t 1) (t 2) (t 3) (l 2)
  let z₃ := sh3 a b (t 0) (t 1) (t 2) (t 3) (l 3)
  CY (k h) (j h) z₁ z₂ z₃ - dotY (k h) (j h) (δ (k h)) (δ (j h)) (t 1) (t 2) (t 3)
    -(k h)^2*v 1/2+(k h)^2*j h*v 2

theorem middleY_real (rows : FieldRows h r) :
    (realBridge h).rel (Lead.gLower m r) (middleY h r) := by
  have a := gLower_real h r rows
  have eq := (exact_corrections h r).2
  obtain ⟨_,u,v,w⟩ := exact_shifts h r
  dsimp only at eq
  rw [eq,u,v,w] at a
  exact a

theorem measured_no_fifth (rows : FieldRows h r) :
    (realBridge h).rel (fun s => Lead.baseG (Lead.par m r) (low m s.val)) (GY h r) ∧
    (realBridge h).rel (Lead.gLower m r) (middleY h r) ∧
    (realBridge h).rel (Lead.yLower m r) (Cubic.Y0 δ (fr h r) (g h r) (p h r)) ∧
    δ (δ (GY h r)) + δ (middleY h r) + Cubic.Y0 δ (fr h r) (g h r) (p h r) = 0 := by
  have a := baseG_real h r rows
  have b := middleY_real h r rows
  have c := yLower_real h r rows
  exact ⟨a,b,c,physical_y h r rows a b c⟩

end QSR.Integration.Ord.AxisField.Fast
