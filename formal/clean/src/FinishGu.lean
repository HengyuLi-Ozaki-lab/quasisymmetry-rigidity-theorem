import BridgeGu
import CollapseGu
import Final0ar
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT
open HarmonicGt FastGe Bound0y
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 94000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining}


theorem simple {N κ β η T J : ℝ} {x σ : K}
    (a : HarmonicGt.Orbit h N κ β η T J x σ)
    (rows : FieldRows h r) (hq : r.p₂ 1=0) :
    ex0 N (tbB m r) (diff m r) (m.b*m.lam) κ T J (m.b*r.K₀)=0 ∧
    ex1 N (tbB m r) (diff m r) (m.b*m.lam) κ T J (m.b*r.K₀)=0 ∧
    ex2 N (tbB m r) (diff m r) (m.b*m.lam) κ T J (m.b*r.K₀)=0 := by
  have c := rates a
  have vanish0 := vanish c rows hq
  have eq : realInclusion (m.a*m.b^3) =
      realInclusion κ^2 * realInclusion T * (realInclusion T - 1) * realInclusion J^2 / 4 := by
    have v : m.a*m.b^3=κ^2*T*(T-1)*J^2/4 := by linear_combination a.lab/4
    rw [v]
    simp only [map_div₀,map_ofNat,map_mul,map_pow,map_sub,map_one]
  rw [eq, collapse] at vanish0
  exact exterior_zero x a.tr N (tbB m r) (diff m r) (m.b*m.lam) κ T J (m.b*r.K₀)
    ((mul_eq_zero.mp vanish0).resolve_left (pow_ne_zero 3 (nonzero_v c)))

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
