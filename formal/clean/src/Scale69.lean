import Singular68
import Iterate69
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

structure Tangent69 (O : ValuationSubring K) (η : K) : Prop where
  ne : η ≠ 0
  tiny : Reduces O η 0
  inside : η ∈ intrinsic h
  x : η * X h ∈ O
  du : η * δ (U h) ∈ O
  pivot : (η = (X h)⁻¹ ∧ η * X h = 1) ∨
          (η = (δ (U h))⁻¹ ∧ η * δ (U h) = 1)
  log : ∀ z ∈ intrinsic h, η * δ z / z ∈ O
  regular : ∀ z ∈ intrinsic h, z ∈ O → η * δ z ∈ O
  ideal : ∀ z ∈ intrinsic h, Reduces O z 0 → Reduces O (η * δ z) 0
  jets : ∀ z ∈ intrinsic h, ∀ i : ℕ, η^i * δ^[i] z / z ∈ O
  scale : ∀ i : ℕ, η^i * δ^[i] η / η ∈ O

theorem tangent69 (ctrl : Controlled67 h O) (bad : X h ∉ O ∨ δ (U h) ∉ O) :
    ∃ η, Tangent69 h O η := by
  obtain ⟨η,ne,tiny,x,du,pivot⟩ := normalize69 _ _ bad
  have log := ctrl η (as_member tiny) x du
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mem : η ∈ intrinsic h := by
    rcases pivot with ⟨q,_⟩|⟨q,_⟩
    · rw [q]; exact inv_mem (lo (first_coords h).2.2.2)
    · rw [q]; exact inv_mem (intrinsic_stable h _ (lo (first_coords h).2.2.1))
  refine ⟨η,ne,tiny,mem,x,du,pivot,log,?_,fun _ p => small_der67 log p,
    fun _ p => iterate69 (intrinsic_stable h) log p,iterate69 (intrinsic_stable h) log mem⟩
  intro z p m
  by_cases nz : z = 0
  · rw [nz,map_zero,mul_zero]; exact O.zero_mem
  have q := O.toSubring.mul_mem (log z p) m
  rwa [div_mul_cancel₀ _ nz] at q

def ScaledPole69 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧
    (η / ((k h)⁻¹)^2 ∈ O ∨ Reduces O (((k h)⁻¹)^2 / η) 0)

theorem measured_scale69 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : ScaledPole69 h := by
  obtain ⟨O,co,w,v,sm,hw,hv,ctrl,ind,bad⟩ := measured_singular68 h r rows f mf rank
  obtain ⟨η,s⟩ := tangent69 h ctrl bad
  refine ⟨O,co,w,v,η,sm,hw,hv,ctrl,ind,s,or_iff_not_imp_left.mpr ?_⟩
  intro pole
  obtain ⟨e,one,_,z⟩ := pole_inverse pole
  have val := eq_inv_of_mul_eq_one_left one
  rw [inv_div] at val
  exact ⟨e,val,z⟩

end QSR.Integration.Ord.AxisField.Lower
