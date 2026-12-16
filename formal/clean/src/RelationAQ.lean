import TestAQ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAQ
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]


theorem relation {σ : ℕ → K} (e : Env O σ) (z5 : Reduces O (σ 5) 0)
    (z11 : Reduces O (σ 11) 0)
    (base : Reduces O (4*σ 6*σ 4 - 2*σ 2*σ 0) 0)
    {c : K} (cc : Correct σ c strip5AI) :
    Reduces O (8*(2*σ 2*σ 0)*c + (-12288*σ 1*σ 0^5*σ 2^2*σ 4^7)*actual σ) 0 := by
  obtain ⟨x,ix,cx⟩ := valueAI e good rfl
  have mon := (((pval_spec σ e.nz codescaleB).mul cc).plus
    ((pval_spec σ e.nz codescaleC).mul (pval_spec σ e.nz codeFF))).plus
      (((pval_spec σ e.nz codebase).mul cx).neg)
  have r := vanish e z5 z11 mon agrees
  change Reduces O (8*(2*σ 2*σ 0)*c + (-12288*σ 1*σ 0^5*σ 2^2*σ 4^7)*actual σ +
    -((4*σ 6*σ 4 - 2*σ 2*σ 0)*x)) 0 at r
  have h := r.add (smulW1f base ix)
  rwa [add_assoc _ (-_),neg_add_cancel,add_zero,zero_add] at h

end QSR.Integration.Ord.AxisField.Lower.FourthAQ
