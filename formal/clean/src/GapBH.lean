import DriftBH
import LoadsBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {η : K} {co : ConstantsIn O}
theorem Source.solveM (s : Source O ρ θ σ τ) :
    Matched O θ (ρ^9) (gapM.eval σ) (gapM.eval τ) := by
  have i := s.fixed (-4) (by decide) (by decide +kernel :
    check dblBB 9 0 0 (subHW1j coefMP (.lit (-4)))=true)
  have t := s.readP
  change Matched _ _ _ (coefMP.eval σ*gapM.eval σ+ZeroBE.adjP.eval σ)
    (coefMP.eval τ*gapM.eval τ+ZeroBE.adjP.eval τ) at t
  exact i.strip (t.pop s.adjustP)

theorem Source.solveQ (s : Source O ρ θ σ τ)
    (md : Matched O θ (ρ^9) (gapD.eval σ) (gapD.eval τ))
    (mm : Matched O θ (ρ^9) (gapM.eval σ) (gapM.eval τ)) :
    Matched O θ (ρ^9) (gapQ.eval σ) (gapQ.eval τ) := by
  have i := s.fixed 24 (by decide) (by decide +kernel :
    check dblBB 9 0 0 (subHW1j coefHQ (.lit 24))=true)
  have t := s.readH
  change Matched _ _ _
    (coefHD.eval σ*gapD.eval σ+coefHM.eval σ*gapM.eval σ+(coefHQ.eval σ*gapQ.eval σ+ZeroBE.adjH.eval σ))
    (coefHD.eval τ*gapD.eval τ+coefHM.eval τ*gapM.eval τ+(coefHQ.eval τ*gapQ.eval τ+ZeroBE.adjH.eval τ)) at t
  have w := s.toCoupled
  exact i.strip ((t.popLeft ((md.mul (w.bound _)).add (mm.mul (w.bound _)))).pop s.adjustH)

theorem Source.solveG (s : Source O ρ θ σ τ)
    (md : Matched O θ (ρ^9) (gapD.eval σ) (gapD.eval τ))
    (mm : Matched O θ (ρ^9) (gapM.eval σ) (gapM.eval τ))
    (mq : Matched O θ (ρ^9) (gapQ.eval σ) (gapQ.eval τ)) :
    Matched O θ (ρ^9) (ZeroBE.g.eval σ) (ZeroBE.g.eval τ) := by
  have t := s.readG
  change Matched _ _ _
    (coefGD.eval σ*gapD.eval σ+coefGM.eval σ*gapM.eval σ+
      (coefGQ.eval σ*gapQ.eval σ+((Form65.lit 4).eval σ*ZeroBE.g.eval σ+ZeroBE.adjG.eval σ)))
    (coefGD.eval τ*gapD.eval τ+coefGM.eval τ*gapM.eval τ+
      (coefGQ.eval τ*gapQ.eval τ+((Form65.lit 4).eval τ*ZeroBE.g.eval τ+ZeroBE.adjG.eval τ))) at t
  have w := s.toCoupled
  have u := t.popLeft ((md.mul (w.bound coefGD)).add (mm.mul (w.bound coefGM)))
  have v := u.popLeft (mq.mul (w.bound coefGQ))
  exact (s.numeral 4 (by decide)).strip (v.pop s.adjustG)

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
