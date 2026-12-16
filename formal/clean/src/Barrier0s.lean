import Trace0s
import Base0s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0s
open QSR.Target QSR.LocalJet Third IsLocalRing Fast EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

variable {A M : IntermediateField ℂ K} [Algebra A M] [Fits A M] [FiniteDimensional A M]

theorem operator_trace {D : Derivation ℂ K K} (sd : Stable D A) (sD : Stable D M)
    (y : A) (x : M) :
    Algebra.trace A M (x-(2*y) • restricted sD x) =
      Algebra.trace A M x-2*y*restricted sd (Algebra.trace A M x) := by
  rw [map_sub,map_smul,smul_eq_mul,partial_trace sd sD]

theorem barrier [Algebra.IsSeparable A M] (Y : K) (eq : A = IntermediateField.adjoin ℂ {Y})
    (stable : Stable δ M) (inside : Y∈M) (nd : δ Y ≠ 0) (x : M)
    (fin : Mild Y x)
    (lim : ∀ O : ValuationSubring K, ConstantsIn O → Y∉O → Reduces O ((x:K)/Y) 0)
    (zero : ∀ O : ValuationSubring K, ConstantsIn O → Reduces O Y 0 → Reduces O (x:K) 0)
    (c : ℂ) (nc : c≠0)
    (endval : ∀ P : ValuationSubring K, ConstantsIn P → Y∉P →
      Reduces P ((x:K)-2*Y*δ (x:K)/δ Y-algebraMap ℂ K c) 0) : False := by
  let y : A := ⟨Y,by rw [eq];exact IntermediateField.mem_adjoin_simple_self ℂ Y⟩
  have sd : Stable (partialD Y) A := by rw [eq];exact partial_base nd
  have sD := partial_field inside stable
  have tr := free nd
  obtain ⟨O,co,out⟩ := place_over_field ℂ tr
  have hx := trace_vanish Y eq tr x fin lim zero
  have hv := operator_trace sd sD y x
  rw [hx,map_zero,mul_zero,sub_zero] at hv
  apply trace_nonzero (A:=A) O co _ nc _ hv
  intro P cmp
  have n : Y∉P := fun i => out ((cmp y).mpr i)
  have step : ((x-(2*y) • restricted sD x : M):K) = (x:K)-2*Y*δ (x:K)/δ Y := by
    rw [Algebra.smul_def]
    change (x:K)-((algebraMap A M (2*y):M):K) * partialD Y (x:K) = _
    rw [Fits.agree,partialD,Derivation.smul_apply,smul_eq_mul]
    change (x:K)- (2*Y) * ((δ Y)⁻¹*δ (x:K)) = _
    ring
  rw [step]
  exact endval P (same_constants co cmp) n

end QSR.Integration.Ord.AxisField.Lower.Time0s
