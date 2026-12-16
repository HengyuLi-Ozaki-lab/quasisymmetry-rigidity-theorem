import FinalW0o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}
noncomputable def Ends0W0o (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → X h∉O → W h∈O → RegularW0o h O

noncomputable def Ends1W0o (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 →
    X h∉O → RegularW0o h O

theorem ends0W0o (r : Remaining) (rows : FieldRows h r) (prev : EndsW0j h) : Ends0W0o h := by
  intro O co out bad mw
  obtain ⟨_,R,g,t⟩ := (prev O co out).resolve_left (fun p => bad p.1)
  exact fixedW0o r rows (R:=R) ⟨g,mw⟩ (t.resolve_right (fun q => q.1 mw)).2.1

theorem ends1W0o (r : Remaining) (rows : FieldRows h r)
    (cur : CurvatureTwo h) (prev : EndsW1o h) : Ends1W0o h := by
  intro O base st bad
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have mw : W h∈O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  have sm := (prev.2 O base st).1
  obtain ⟨b,eq,_,sz⟩ := pole_inverse bad
  have ti : Reduces O (X h)⁻¹ 0 := ⟨b,eq_inv_of_mul_eq_one_left eq,sz⟩
  have su := sm.mul ti
  rw [←div_eq_mul_inv,zero_mul] at su
  obtain ⟨R,g⟩ := movingW1i h cur.2.2 base st bad su
  have f : ClockW0j h O (X h)⁻¹ R :=
    ⟨co,st,g.te,g.ne,g.me,g.one,g.log,g.still,g.de,g.pos,g.strict⟩
  exact fixedW0o r rows (R:=R) ⟨f,mw⟩ (prev.1 O base st).2.1


end QSR.Integration.Ord.AxisField.Lower
