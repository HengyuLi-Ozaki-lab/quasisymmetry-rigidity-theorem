import DefAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

theorem differential (η x e d y : K) :
    288*(η*δ (full x e d y)) =
      facx x e d y*(η*δ x)+faceE x e d y*(η*δ e)
      +facd x e d y*(η*δ d)-4*facy x e d y*(η*δ y) := by
  have h1 : δ (1:K)=0 := by simpa using δ.map_natCast 1
  simp only [h1,full,pow_succ,pow_zero,mul_one,Derivation.leibniz,
    smul_eq_mul,map_add,map_neg,map_sub,Fast.derivative_numeral δ 2,
    Fast.derivative_numeral δ 3,
    Fast.derivative_numeral δ 4,
    Fast.derivative_numeral δ 16,
    Fast.derivative_numeral δ 24,
    Fast.derivative_numeral δ 32,
    Fast.derivative_numeral δ 48,
    Fast.derivative_numeral δ 64,
    Fast.derivative_numeral δ 144,
    Fast.derivative_numeral δ 160,
    Fast.derivative_numeral δ 192,
    Fast.derivative_numeral δ 288]
  unfold facx faceE facd facy
  ring

end QSR.Integration.Ord.AxisField.Lower.OriginAG
