import TorqueW1i
import ActiveW1i
import ThresholdW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

def EndW1i : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 →
    (∀ μ : K, μ∈O → μ*X h∈O → μ*U h∈O → LogW1e h O μ) ∧
    ((U h∈O ∧ X h∈O ∧ ¬Reduces O (δ (W h)) 0) ∨
     (U h∉O ∧ X h/U h∈O ∧ ActiveW1i h O) ∨
     (X h∉O ∧ Reduces O (U h/X h) 0 ∧
       (∀ co : ConstantsIn O, RatiosW1i h O co) ∧ TorqueW1i h O ∧
       ∃ R, MovingW1i h O (X h)⁻¹ R ∧
        ((Reduces O (U h) 0 ∧ Reduces O (X h/k h^2) 0) ∨
         (U h∉O ∧ X h/k h^2∉O ∧ Reduces O ((X h)⁻¹*k h^2) 0 ∧ PosIW1i (R-2)))))

theorem endW1i (r : Remaining) (rows : FieldRows h r) (c : CurvatureTwo h)
    (poles : PoleW1g h) : EndW1i h := by
  intro O base st
  have fin := c.2.2
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  refine ⟨fun _ hm hx hu => logBoundW1i h base st hm hx hu fin,?_⟩
  by_cases bounded : U h∈O ∧ X h∈O
  · obtain ⟨iu,ix⟩ := bounded
    exact .inl ⟨iu,ix,((poles _ base st iu).2.resolve_right (fun t => t.1 ix)).2⟩
  right
  by_cases active : U h∉O ∧ X h/U h∈O
  · exact .inl ⟨active.1,active.2,activeW1i h r rows fin base st active.1 active.2⟩
  have peak : X h∉O ∧ Reduces O (U h/X h) 0 := by
    by_cases iu : U h∈O
    · have bad : X h∉O := fun i => bounded ⟨iu,i⟩
      obtain ⟨v,p,_,s⟩ := pole_inverse bad
      rw [div_eq_inv_mul]
      exact ⟨bad,smulW1f (show Reduces O (X h)⁻¹ 0 from ⟨v,eq_inv_of_mul_eq_one_left p,s⟩) iu⟩
    · have bad : X h/U h∉O := fun i => active ⟨iu,i⟩
      obtain ⟨v,p,_,s⟩ := pole_inverse bad
      have e := eq_inv_of_mul_eq_one_left p
      rw [inv_div] at e
      refine ⟨fun i => bad ?_,v,e,s⟩
      rw [div_eq_mul_inv]
      exact O.toSubring.mul_mem i ((O.mem_or_inv_mem _).resolve_left iu)
  obtain ⟨R,g⟩ := movingW1i h fin base st peak.1 peak.2
  have f := ratiosW1i r rows g
  refine .inr ⟨peak.1,peak.2,f,torqueW1i g co (f co),R,g,?_⟩
  by_cases iu : U h∈O
  · have v := (poles _ base st iu).2.resolve_left (fun t => peak.1 t.1)
    exact .inl ⟨v.2.1,scaleW1h h r rows poles _ base st iu⟩
  exact .inr ⟨iu,thresholdW1i r rows g iu⟩

end QSR.Integration.Ord.AxisField.Lower
