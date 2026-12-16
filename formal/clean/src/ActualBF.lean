import PhysicalBF
import GapBF
import ProjectBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF
open OriginAG
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}
theorem impossible
    (a : Physical h s O r σ)
    (rows : FieldRows h r) (st0 : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0) (hs : putConstant co s≠0)
    (ha : Tiny134 O ((originE h s)^2) (originA h s))
    (hz : Tiny134 O ((originE h s)^2) (shift h s))
    (rx : Reduces O (originX h/originE h s) (1/8)) :
    False := by
  letI : CharZero (ResidueField O) := co.characteristic
  let ρ := originE h s
  have nr : ρ≠0 := chart.nzE
  have sr : Reduces O ρ 0 := chart.redE
  obtain ⟨st,mv,x,y,z,b₀,rf⟩ := source a rows st0 g chart hw hu face mz nz hs ha hz rx
  obtain ⟨θ,d⟩ := select st nr sr (as_member y)
  obtain ⟨base,anch⟩ := d.windows nr sr g mv.old st
  obtain ⟨dy,bb,cc,ff⟩ := project st mv g (rf θ d) anch d base
  exact none st d base x y (by norm_num) z b₀ dy bb cc ff

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
