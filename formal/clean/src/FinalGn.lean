import PhaseGn
import OrdinaryGn

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.BoundedGn
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x Bound0y
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {r : Remaining}
def HalfCase (h : Ready u m) (r : Remaining) : Prop :=
  ∃ C : ℝ, Spectrum0x.P h=realInclusion C ∧ r.p₂ 1=0 ∧ Bound0y.diff m r=1 ∧ X h=W h/2 ∧
    FaceZ.torque h=realInclusion m.lam/2-realInclusion C/(4*realInclusion m.a)-
      realInclusion m.a/(2*(k h)^2)

theorem half (spec : Spectrum0x.Spectrum h r) (bounded : Bound0y.Consequences h r)
    (tk : Transcendental ℂ (k h)) (ty : Transcendental ℂ (mass h))
    (ordinary : ∃ s, Pivot.Ordinary m s) (fin : Finite h) (sl : Slow h) :
    HalfCase h r := by
  obtain ⟨C,hC,q,hd⟩ := structure_of_slow spec bounded tk ty fin sl
  rcases hd with ⟨_,hx,ht⟩|hd
  · exact (exclude_two ordinary hx ht).elim
  exact ⟨C,hC,q,hd⟩

end QSR.Integration.Ord.AxisField.Lower.BoundedGn
