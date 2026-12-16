import Profiles34
import Binormal34

/-! All derivative orders of the two volume-determined binormal components. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2000000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem binormal_seq (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (u0 : f.Seq 0 ((q h r).u 0 ()) (QU0 h r))
    (u1 : f.Seq 0 ((q h r).u 1 ()) (QU1 h r))
    (u2 : f.Seq 0 ((q h r).u 2 ()) (QU2 h r)) :
    f.Seq 0 ((q h r).v 0 ()) (QV0 h r) ∧ f.Seq 0 ((q h r).v 1 ()) (QV1 h r) := by
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have pair : k h ∈ L h 0 ∧ j h ∈ L h 0 := pair_mem δ (k h) (j h) (le_refl 0)
  have two : (2:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 2
  have nk := neg_mem (pow_mem pair.1 2)
  obtain ⟨v0,v1,_⟩ := binormal_offsets h r f mf
  rw [v0,v1]
  constructor
  · apply (Fiber.Seq.scale ds dl nk ((u0.scale ds dl two).sub
      (u1.scale ds dl pair.2))).congr
    intro n
    unfold QU0 QU1 QV0 tilt
    ring
  · apply ((Fiber.Seq.scale ds dl nk (u1.sub
      (u2.scale ds dl (mul_mem pair.2 two)))).div ds dl two).congr
    intro n
    unfold QU1 QU2 QV1 tilt
    ring

end QSR.Integration.Ord.AxisField.Third
