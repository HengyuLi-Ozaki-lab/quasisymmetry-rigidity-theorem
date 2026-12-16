import Rot35
import MarkedForce35

/-! Two of the four coefficient tests from the genuine input. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2100000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def LowTests : Prop :=
  let X := Xlead h r
  let Z := Ylead h r
  let S := 2*(f.x*X 1+f.y*Z 1)
  let M := Cubic.M (fr h r) (p h r)
  let Y := Cubic.Y (fr h r) (p h r)
  f.W 1 (Y - areaScale h r*(f.x*Z 2-f.y*X 2)) ∧
  f.W 1 (M-j h*Y-dotScale h r*((X 1)^2+(Z 1)^2+S*Z 1/2))

def HighTests : Prop :=
  let X := Xlead h r
  let Z := Ylead h r
  let S := 2*(f.x*X 1+f.y*Z 1)
  let Y0 := Cubic.Y0 δ (fr h r) (g h r) (p h r)
  f.W 2 (Y0-areaScale h r*(f.x*Z 3-f.y*X 3+X 1*Z 2-Z 1*X 2)) ∧
  f.W 2 (erest h r-j h*Y0-dotScale h r*(6*(X 1*X 2+Z 1*Z 2)-S*Z 2/2))

theorem measured_high (rows : FieldRows h r) (mf : MeasuredFiber h f) : HighTests h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨a,b⟩ := marked_forced h r f rows mf
  obtain ⟨c,e⟩ := rot_source h r f rows mf
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  have sc := layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide) (scales h r).2.2.1
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have hz : f.W 2 (Ylead h r 2) := (hy 1).rep
  have err := ((Fiber.W.left sc (f.radial_first hx hy).error).mul hz).div two
  unfold HighTests
  dsimp only
  constructor
  · convert a.add c using 1
    ring
  · convert (b.add e).sub err using 1
    ring

theorem jet_iff_low (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    JetTests h r f ↔ LowTests h r f := by
  have t := measured_high h r f rows mf
  exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,t⟩⟩

theorem low_top (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tests : LowTests h r f) : f.TopDrop :=
  jet_top h r f rows mf ((jet_iff_low h r f rows mf).mpr tests)

theorem cases_of_low (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (alts : Alternatives h f) (tests : LowTests h r f) (faces : FacesOnly h f) :
    f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ f.ell ∈ L h 2 ∧
    ((BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) = 4) ∨
      (¬BaseIndependent h ∧ (Algebra.trdeg ℂ (intrinsic h) = 1 ∨
        Algebra.trdeg ℂ (intrinsic h) = 2 ∨ Algebra.trdeg ℂ (intrinsic h) = 3))) :=
  cases_of_drop h f rows mf alts (low_top h r f rows mf tests) faces

end QSR.Integration.Ord.AxisField.Third
