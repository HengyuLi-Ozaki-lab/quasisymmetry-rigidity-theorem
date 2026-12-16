import Exclude71
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

def Vertical71 (O : ValuationSubring K) (η : K) :=
  Reduces O (η * X h) 0 ∧ η = (δ (U h))⁻¹ ∧ η * δ (U h) = 1 ∧
  ∀ i : ℕ, Reduces O (η^(i+1) * δ^[i] (X h)) 0

theorem vertical71 (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w v : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (sr : Reduces O (η / (k h)⁻¹^2) 0) : Vertical71 h O η := by
  have sm := not_fast71 h r rows co st g hw hu sr
  have right := g.pivot.resolve_left (by
    rintro ⟨_,e⟩
    rw [e] at sm
    exact zero_ne_one (sm.unique (Reduces.one O)))
  refine ⟨sm,right.1,right.2,fun i => ?_⟩
  by_cases nz : X h = 0
  · rw [nz,Function.iterate_fixed (map_zero δ) i,mul_zero]
    exact Reduces.zero O
  have mx : X h ∈ intrinsic h :=
    (show L h 1 ≤ intrinsic h from layer_le δ _ _ (fun i _ => seeds δ _ _ i))
      (first_coords h).2.2.2
  have a := sm.mul (Reduces.self (⟨_,g.jets _ mx i⟩ : O))
  dsimp only at a
  rwa [zero_mul,mul_assoc η (X h),mul_div_cancel₀ _ nz,← mul_assoc,← pow_succ'] at a

def Constrained71 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η)

theorem measured_constraint71 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Constrained71 h := by
  obtain ⟨O,co,w,v,η,st,hw,hu,c,i,g,eq⟩ := measured_edge70 h r rows f mf rank
  exact ⟨O,co,w,v,η,st,hw,hu,c,i,g,eq,vertical71 h r rows co st g hw hu⟩

end QSR.Integration.Ord.AxisField.Lower
