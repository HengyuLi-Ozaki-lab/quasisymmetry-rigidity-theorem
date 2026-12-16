import LayerTB
import ReadRTB
import ReadHTB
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
namespace CommonTB
open FaceZ





variable {η ρ : K} {R : ResidueField O}

theorem tail (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (bnd : Scale O (η*k h) ρ)
    (rw : Reduces O (η*W h) (-R)) (rt : η*torque h∈O) :
    Reduces O (evalR (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) ((η*k h)^2) (η) (η*(k h)⁻¹^2) (η*W h) (η*X h) (η^2*δ (X h)) (η^3*δ (δ (X h))) (η*torque h) (η^2*δ (torque h)) (η^3*δ (δ (torque h)))/ρ) 0 ∧
    Reduces O (evalH (realInclusion m.a) (realInclusion m.lam) (realInclusion (r.p₂ 2)) ((η*k h)^2) (η) (η*(k h)⁻¹^2) (η*W h) (η*X h) (η^2*δ (X h)) (η^3*δ (δ (X h))) (η^4*δ (δ (δ (X h)))) (η*torque h) (η^2*δ (torque h)) (η^3*δ (δ (torque h))) (η^4*δ (δ (δ (torque h))))/ρ) 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have di : (k h)⁻¹*(η*k h)=η := by field_simp
  have b := CommonTA.physical (q:=false) r g (as_member rw) g.st (as_member bnd.st)
    (mul_ne_zero g.ne nk) (by change (k h)⁻¹*(η*k h)^0*k h=1
                              rw [pow_zero,mul_one,inv_mul_cancel₀ nk])
    (by change (k h)⁻¹*(η*k h)^1=η
        rw [pow_one,di]) (by rw [di];exact rt)
  have pr := (runCode_spec h r codeR).plus (correctLower r rows).neg
  have vh := ((PackT.Correct.lit (symbolW0q h r) 3).mul
    (PackT.Correct.atom _ 2)).mul (correctShift r rows 3)
  rw [mul_zero] at vh
  have ph := (runCode_spec h r codeH).plus vh.neg
  rw [neg_zero,add_zero] at pr ph
  have r0 := smulW1f (b.transfer pr checkR) bnd.mt
  have h0 := smulW1f (b.transfer ph checkH) bnd.mt
  rw [←readR,←readH]
  constructor
  · convert r0 using 1
    have p := congrArg (fun u : K => u^4) di
    dsimp only at p
    linear_combination -(readW0q h r codeR/ρ)*p
  · convert h0 using 1
    have p := congrArg (fun u : K => u^5) di
    dsimp only at p
    linear_combination -(readW0q h r codeH/ρ)*p

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
