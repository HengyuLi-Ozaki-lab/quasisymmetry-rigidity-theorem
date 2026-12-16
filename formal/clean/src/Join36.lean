import Eliminate36
import VolScale36

/-! Differentiating the two lower tangent traces recovers the position
contractions up to the volume terms and a first-weight error. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2000000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem exact_corrections :
    let κ := k h
    let J := j h
    let t := fun i => (p h r).t i ()
    let z := shifts h r
    let v := fun i => (g h r).vol i ()
    Cubic.M (fr h r) (p h r) - δ (GM h r) =
      CM κ J (z 0) (z 1) (z 2) - dotM κ J (δ κ) (δ J) (t 0) (t 1) (t 2)
        -κ^2*v 0+κ^2*J*v 1/2 ∧
    Cubic.Y (fr h r) (p h r) - δ (GY h r) =
      CY κ J (z 1) (z 2) (z 3) - dotY κ J (δ κ) (δ J) (t 1) (t 2) (t 3)
        -κ^2*v 1/2+κ^2*J*v 2 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro κ J t z v
  have hk := (coeff h r).hk
  obtain ⟨m1,y1⟩ := combine_forms (fr h r) (g h r) hk
  let u := fun i => κ*(p h r).u i ()
  change Cubic.M (fr h r) (p h r) = CM κ J (u 0) (u 1) (u 2) -
    κ^2*v 0 + κ^2*J*v 1/2 at m1
  change Cubic.Y (fr h r) (p h r) = CY κ J (u 1) (u 2) (u 3) -
    κ^2*v 1/2 + κ^2*J*v 2 at y1
  have e (i) : z i = u i - δ (t i) := rfl
  have a : GM h r = CM κ J (t 0) (t 1) (t 2) := rfl
  have b : GY h r = CY κ J (t 1) (t 2) (t 3) := rfl
  rw [a,b,m1,y1,derivative_CM _ _ _ _ _ hk,derivative_CY _ _ _ _ _ hk,e,e,e,e]
  constructor
  · unfold CM
    ring
  · unfold CY
    ring

theorem corrected_pairs (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let κ := k h
    let J := j h
    let v := fun i => (g h r).vol i ()
    f.W 1 (Cubic.M (fr h r) (p h r)-δ (GM h r)+κ^2*v 0-κ^2*J*v 1/2) ∧
    f.W 1 (Cubic.Y (fr h r) (p h r)-δ (GY h r)+κ^2*v 1/2-κ^2*J*v 2) := by
  obtain ⟨x,y⟩ := exact_corrections h r
  obtain ⟨a,b⟩ := cancel_lower h r f rows mf
  intro κ J v
  rw [x,y]
  constructor
  · convert a using 1
    dsimp only [κ,J,v]
    ring
  · convert b using 1
    dsimp only [κ,J,v]
    ring

end QSR.Integration.Ord.AxisField.Third
