import BridgeW1m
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

variable {x y z D : ResidueField O} {γ v : K}

noncomputable def RemainsW1m (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 → U h∉O →
    ¬ (RatesW1m O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ ∧
       LeadW1m O (xkW1m h) (ykW1m h) (zkW1m h) (W h) (U h)⁻¹)

theorem remainsW1m (j : EndsW1j h) (d : EndW1m h) : RemainsW1m h := by
  intro O base st pu claim
  have nu : U h≠0 := by intro e;rw [e] at pu;exact pu O.zero_mem
  have lg : LogW1e h O (U h)⁻¹ := by
    rcases j O base st with a|a|a
    · exact False.elim (pu a.1)
    · exact a.2.2.1
    · exact False.elim (pu (as_member a.2.1))
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  obtain ⟨me,mx,my,mw'⟩ := memW1m h
  exact d O base st pu (bridgeW1m lg me mx my mw' (base _ mw) (shearW1m base st nu)
    (zRateW1m nu) claim.1 claim.2)

theorem integralW1m (j : EndsW1j h) (d : EndW1m h) (base : ∀ z ∈ FW1g h, z∈O)
    (st : Reduces O (k h)⁻¹ 0)
    (u : U h∉O → RatesW1m O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹)
    (v : U h∉O → LeadW1m O (xkW1m h) (ykW1m h) (zkW1m h) (W h) (U h)⁻¹) :
    U h∈O := by
  by_contra pu
  exact remainsW1m j d O base st pu ⟨u pu,v pu⟩

end QSR.Integration.Ord.AxisField.Lower
