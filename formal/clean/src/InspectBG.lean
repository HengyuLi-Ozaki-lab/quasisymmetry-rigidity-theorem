import LinearBG
import ChartBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ ω : K}
variable {σ : ℕ → K}

theorem projectLinearBG {f p q r : Form65} {n : ℕ} {l : LinearBG}
    (a : SourceBG h O η ρ σ) (e : σ 10=ρ)
    (s : QuadBG.Setup O (localBG σ ρ) ω)
    (small : Tiny134 O ((ρ^2)^5) (f.eval σ))
    (le : n+2 ≤ 10) (test : testedBG f p q r n=true)
    (jet : zeroCheck (QuadBG.cut (subHW1j (reducedBG p q r) l.val)).val.code=true) :
    Tiny134 O ω (l.val.eval (localBG σ ρ)) := by
  have d := s.exact jet
  rw [subHW1j_eval] at d
  exact (rescale (pow_ne_zero 2 a.nr) s.rr (scaleBG a e small le test)).right140 d

end QSR.Integration.Ord.AxisField.Lower.OriginAS
