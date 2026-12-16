import SheetTO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTO
open FaceZ





open CommonTL Time0s Time0t CommonTN

theorem trans (co : ConstantsIn O) (out : k h∉O) : Transcendental ℂ (U₀ h) := by
  intro z
  haveI := IntermediateField.isAlgebraic_adjoin_simple z.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {U₀ h})
  have mw := IntermediateField.mem_adjoin_simple_self ℂ (U₀ h)
  rw [eq] at mw
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp mw
  have kum : U₀ h ∈ O := by rw [←hv];exact co v
  have sm : Reduces O (k h)⁻¹ 0 := (small_iff (inv_ne_zero (inc_ne (curvature_nonzero h)))).mpr
    (by rwa [inv_inv])
  have sm2 := sm.pow 2
  rw [zero_pow (by decide : (2:ℕ)≠0)] at sm2
  have q := smulW1f sm2 kum
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  rw [U₀,←mul_pow,inv_mul_cancel₀ nk,one_pow] at q
  exact one_ne_zero ((Reduces.one O).unique q)

open Polynomial

theorem peel (a : ℝ) (p : Polynomial ℂ)
    (h : Polynomial.C (a:ℂ) + Polynomial.X*p = 0) : a=0 ∧ p=0 := by
  have z := congrArg (Polynomial.eval 0) h
  simp only [eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at z
  rw [z,map_zero,zero_add] at h
  exact ⟨Complex.ofReal_eq_zero.mp z,(mul_eq_zero.mp h).resolve_left X_ne_zero⟩

theorem coefficients (x : K) (tr : Transcendental ℂ x) (a b c d e f : ℝ)
    (eq : realInclusion a+x*(realInclusion b+x*(realInclusion c+x*(realInclusion d+x*(realInclusion e+x*realInclusion f))))=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  let C' := fun y : ℝ => Polynomial.C (y:ℂ)
  have h : C' a+Polynomial.X*(C' b+Polynomial.X*(C' c+Polynomial.X*(C' d+
      Polynomial.X*(C' e+Polynomial.X*C' f))))=0 := by
    apply transcendental_iff.mp tr
    simp only [C',map_add,map_mul,aeval_C,aeval_X]
    exact eq
  obtain ⟨za,h⟩ := peel _ _ h
  obtain ⟨zb,h⟩ := peel _ _ h
  obtain ⟨zc,h⟩ := peel _ _ h
  obtain ⟨zd,h⟩ := peel _ _ h
  obtain ⟨ze,h⟩ := peel _ _ h
  exact ⟨za,zb,zc,zd,ze,Complex.ofReal_eq_zero.mp (Polynomial.C_eq_zero.mp h)⟩


end CommonTO
end QSR.Integration.Ord.AxisField.Lower
