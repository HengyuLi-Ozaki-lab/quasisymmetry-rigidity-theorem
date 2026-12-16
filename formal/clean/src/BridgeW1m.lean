import Mark0W1m
import Mark1W1m
import Mark2W1m
import ShearW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z w η : K}

noncomputable def LeadW1m (O : ValuationSubring K) (x y z w η : K) : Prop :=
  CappedW1m O x y z η 7 1 x → CappedW1m O x y z η 7 1 y →
  CappedW1m O x y z η 7 4 (errorXW1m x y η) → CappedW1m O x y z η 7 4 (errorYW1m x y η) →
  OrderW1m O x y z 6 (markW1m x y z w) ∧
  OrderW1m O x y z 7 (timeW1m η (markW1m x y z w)) ∧
  OrderW1m O x y z 7 (timeW1m η (timeW1m η (markW1m x y z w)))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {h : Ready u m}

theorem bridgeW1m (lg : LogW1e h O η) (me : η∈intrinsic h)
    (mx : x∈intrinsic h) (my : y∈intrinsic h) (mw : w∈intrinsic h)
    (hw : w∈O) (dw : OrderW1m O x y z 4 (timeW1m η w+2))
    (dz : timeW1m η z=(6*x-y)*z)
    (rates : RatesW1m O x y z η) (lead : LeadW1m O x y z w η) :
    OrdersW1m O x y z := by
  obtain ⟨⟨cx,cy⟩,r,s⟩ := reachW1m lg me mx my rates
  obtain ⟨a,b,c⟩ := lead cx cy r s
  have dx : timeW1m η x=speedXW1m x y + errorXW1m x y η := by
    unfold errorXW1m
    ring
  have dy : timeW1m η y=speedYW1m x y + errorYW1m x y η := by
    unfold errorYW1m
    ring
  have w0 : timeW1m η w=(timeW1m η w+2)-2 := by ring
  have w1 : OrderW1m O x y z 2 (timeW1m η (timeW1m η w+2)) := by
    have mm : timeW1m η w+2∈intrinsic h :=
      add_mem (mul_mem me (intrinsic_stable h _ mw)) (natCast_mem _ 2)
    exact (dw.der lg mm).mono (by decide)
  have q := diffMark0W1m dx dy dz w0
  rw [q] at b c
  rw [diffMark1W1m dx dy dz w0 rfl rfl rfl] at c
  have hr : OrderW1m O x y z 4 (errorXW1m x y η) := r 0
  have hs : OrderW1m O x y z 4 (errorYW1m x y η) := s 0
  have hb := dw.mono (show 2≤4 by decide)
  exact ⟨mark0W1m hw (a.mono (by decide)),mark1W1m hw hr hs hb (b.mono (by decide)),
    mark2W1m hw hr hs hb (r 1) (s 1) w1 c⟩

end QSR.Integration.Ord.AxisField.Lower
