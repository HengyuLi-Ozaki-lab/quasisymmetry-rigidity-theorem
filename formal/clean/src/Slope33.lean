import Terms33

/-! Affine principal symbols for every derivative of the two measured
coordinates. Their slopes depend only on the zeroth layer. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem measured_slopes (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    (∀ n, f.Sym n (δ^[n+1] f.x) (Xlead h r (n+1))) ∧
    (∀ n, f.Sym n (δ^[n+1] f.y) (Ylead h r (n+1))) := by
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  have a : (fr h r).a ∈ L h 0 := (L h 0).algebraMap_mem (m.a:ℂ)
  have b : (fr h r).b ∈ L h 0 := (L h 0).algebraMap_mem (m.b:ℂ)
  have km : k h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).1
  have jm : j h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).2
  have two : (2:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 2
  have four : (4:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 4
  have u0 := mul_mem (mul_mem (neg_mem four) (pow_mem km 2)) jm
  have t := mul_mem two (pow_mem km 4)
  have v0 := sub_mem (mul_mem t (add_mem (div_mem b a) (pow_mem jm 2))) two
  obtain ⟨hx,hy⟩ := measured_xy h r f mf
  constructor
  · intro n
    refine ⟨?_,f.affine_velocity ds dl (div_mem (mul_mem four km) a) u0 km hx n⟩
    simpa only [Nat.zero_add] using
      measured_iterate h r f rows mf (Fiber.W.base f.xy_mem.1) (n+1)
  · intro n
    refine ⟨?_,f.affine_velocity ds dl (div_mem t a) v0 jm hy n⟩
    simpa only [Nat.zero_add] using
      measured_iterate h r f rows mf (Fiber.W.base f.xy_mem.2) (n+1)

end QSR.Integration.Ord.AxisField.Third
