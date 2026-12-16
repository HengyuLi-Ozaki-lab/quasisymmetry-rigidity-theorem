import Tower38
import Dependent38
import Span38

/-! The extension and both upper bounds on the identical measured fiber. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (f : Fiber δ (inc (curvature h)) (inc (shear h)))

structure ThirdExtension : Prop where
  quadratic : ∃ a b : L h 2, f.ell^2 + (a:K)*f.ell + (b:K) = 0
  algebraic : IsAlgebraic (L h 2) f.ell
  span : ∀ z ∈ intrinsic h, ∃ a b : L h 2, z = (a:K)+(b:K)*f.ell
  all : ∀ z ∈ intrinsic h, IsAlgebraic (L h 2) z
  same : Algebra.trdeg ℂ (intrinsic h) = Algebra.trdeg ℂ (L h 2)
  six : Algebra.trdeg ℂ (intrinsic h) ≤ 6
  five : ¬ BaseIndependent h → Algebra.trdeg ℂ (intrinsic h) ≤ 5

theorem extension_of_top (mf : MeasuredFiber h f) (top : f.TopDrop) :
    ThirdExtension h f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,_,_,_,_,_,ds,eq3,full⟩ := mf
  have eq := full.trans eq3.symm
  have alg := top.algebraic
  refine ⟨top.quadratic,alg,?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact f.third_span ds top
  · rw [eq]
    exact f.third_algebraic ds alg
  · rw [eq]
    exact f.third_degree ds alg
  · rw [eq]
    exact (f.third_degree ds alg).le.trans f.second_le_six
  · intro dep
    rw [eq]
    exact (f.third_degree ds alg).le.trans (f.second_le_five dep)

end QSR.Integration.Ord.AxisField
