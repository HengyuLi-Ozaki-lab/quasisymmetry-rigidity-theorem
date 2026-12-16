import Lifts76
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

theorem df76 (C : ℂ) :
    let c := algebraMap ℂ K C
    δ (F76 h C) = δ (V76 h) - c * δ (X h) ∧
    δ (δ (F76 h C)) = δ (δ (V76 h)) - c * δ (δ (X h)) ∧
    δ (δ (δ (F76 h C))) = δ (δ (δ (V76 h))) - c * δ (δ (δ (X h))) := by
  simp only [F76,map_sub,Derivation.leibniz,Derivation.map_algebraMap,
    smul_eq_mul,mul_zero,add_zero,and_self]

theorem vrates76 (co : ConstantsIn O) {b v : ResidueField O} (g : Tangent69 h O η)
    (fix : FrozenRate75 h O co η b v) (C : ℂ) (mf : F76 h C ∈ intrinsic h)
    (sm : Reduces O (η * F76 h C) 0) :
    let c := putConstant co C
    Reduces O (η*V76 h) c ∧ Reduces O (η^2*δ (V76 h)) (2*c) ∧
    Reduces O (η^3*δ (δ (V76 h))) (8*c) ∧ Reduces O (η^4*δ (δ (δ (V76 h)))) (48*c) := by
  intro c
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mv : V76 h ∈ intrinsic h := by
    have z := add_mem mf (mul_mem ((intrinsic h).algebraMap_mem C) mx)
    rwa [F76,sub_add_cancel] at z
  have md := intrinsic_stable h _ mv
  have hv : Reduces O (η*V76 h) c := by
    have t := sm.add (co.specialize C)
    rw [F76,mul_sub,mul_left_comm η (algebraMap ℂ K C),fix.2.1,mul_one,
      sub_add_cancel,zero_add] at t
    exact t
  obtain ⟨_,_,all,d,_⟩ := fix
  have hd : Reduces O (η^2*δ (V76 h)) (2*c) := by
    have a := rate75 h g all d mv 1 (by simpa only [pow_one] using hv : Reduces O (η^1*V76 h) c)
    simpa only [Nat.cast_one,mul_one] using a
  have hf : Reduces O (η^3*δ (δ (V76 h))) (8*c) := by
    convert rate75 h g all d md 2 hd using 1
    ring
  refine ⟨hv,hd,hf,?_⟩
  convert rate75 h g all d (intrinsic_stable h _ md) 3 hf using 1
  ring

end QSR.Integration.Ord.AxisField.Lower

