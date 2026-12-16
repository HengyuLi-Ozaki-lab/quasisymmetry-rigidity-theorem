import Assembly36
import Join37
import Derive37
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2200000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem measured_low (rows : FieldRows h r) (mf : MeasuredFiber h f) : LowTests h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨gy,gm⟩ := tangent_symbols h r f rows mf
  obtain ⟨dy,dm⟩ := derive_traces h r f rows mf gy gm
  obtain ⟨cy,cm⟩ := trace_corrections h r f rows mf
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  have sc := layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide) (scales h r).2.2.1
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have hz : f.W 1 (Ylead h r 1) := (hy 0).rep
  have err := ((Fiber.W.left sc (f.radial_first hx hy).error).mul hz).div two
  unfold LowTests
  dsimp only
  constructor
  · convert cy.add dy using 1
    ring
  · convert (cm.add dm).add err using 1
    ring

theorem measured_jet (rows : FieldRows h r) (mf : MeasuredFiber h f) : JetTests h r f :=
  (jet_iff_low h r f rows mf).mpr (measured_low h r f rows mf)

theorem measured_top (rows : FieldRows h r) (mf : MeasuredFiber h f) : f.TopDrop :=
  jet_top h r f rows mf (measured_jet h r f rows mf)

theorem cases_of_faces (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (alts : Alternatives h f) (faces : FacesOnly h f) :
    f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ f.ell ∈ L h 2 ∧
    ((BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) = 4) ∨
      (¬BaseIndependent h ∧ (Algebra.trdeg ℂ (intrinsic h) = 1 ∨
        Algebra.trdeg ℂ (intrinsic h) = 2 ∨ Algebra.trdeg ℂ (intrinsic h) = 3))) :=
  cases_of_drop h f rows mf alts (measured_top h r f rows mf) faces

end QSR.Integration.Ord.AxisField.Third
