import SourceBJ
import PathBJ
import CloseBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB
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
    (rx : Reduces O (originX h/originE h s) (1/4)) (nw : w≠0) :
    False := by
  let τ := liftJet h s σ
  have w₀ : Reduces O (τ 1) w := by rw [show τ 1=_ from a.old.w];exact hw
  obtain ⟨st,mv,θ,e,i⟩ := CornerBJ.source a rows st0 g chart hw hu face mz nz hs ha hz rx
  have arc := e.arc st g mv.old
  have q := arc.rows st i mv g
  exact e.none st (q.short arc st) w₀ nw

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
