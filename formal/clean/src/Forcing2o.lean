import Projection2o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 210000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η P x y : K}
variable {p w t z : ResidueField O} {s : ℂ}

noncomputable def first2o (h : Ready u m) (r : Remaining) (s : ℂ) (η : K) : K :=
  let P := η^2*δ (X h)
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2)
  obs2k P (η*k h^2) (W h) (algebraMap ℂ K s/(η*k h^2)^2)
    (algebraMap ℂ K ((m.a:ℂ)*(3*(m.lam:ℂ)-(r.K₀:ℂ))/s)) x y β η

noncomputable def second2o (h : Ready u m) (r : Remaining) (s : ℂ) (η : K) : K :=
  let P := η^2*δ (X h)
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2)
  rOne2k P (η*k h^2) (W h) (algebraMap ℂ K s/(η*k h^2)^2)
    (algebraMap ℂ K ((m.a:ℂ)*(3*(m.lam:ℂ)-(r.K₀:ℂ))/s)) x y β η

noncomputable def Forcing2o (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (η : K) (p t w X₀ Y₀ B₀ : ResidueField O) : Prop :=
  let S := putConstant co s
  let a := putConstant co (m.a:ℂ)
  let b := putConstant co (m.b:ℂ)
  let lam := putConstant co (m.lam:ℂ)
  let r5 := putConstant co (r.K₀:ℂ)
  let r6 := putConstant co (r.p₂ 0:ℂ)
  let r7 := putConstant co (r.p₂ 1:ℂ)
  let r8 := putConstant co (r.p₂ 2:ℂ)
  let A := S/t^2
  let J := a*(3*lam-r5)/S
  let z := S*t/(4*(p+2))
  let dx := dx2k p t w A X₀ Y₀ B₀ 1
  let dy := dy2k p t w A X₀ Y₀ B₀ 1
  let ddy := ddy2l p t w A X₀ Y₀ B₀ 1
  let w1 := S/t-w^2-a*b
  let w2 := (p-2)*S/t
  let w3 := (p^2-8*p+4)*S/t
  Projection2o h O η η⁻¹ (first2o h r s η) (second2o h r s η) p t w A J X₀ Y₀ B₀ w1
    (residualP2l a b lam w t r5 r6 r7 r8 p S z X₀ Y₀ B₀ dx dy ddy w1 w2 w3)
    (residualH2l a b lam w t r5 r6 r7 r8 p S z X₀ Y₀ B₀ dx dy ddy w1 w2 w3)
    (residualG2l a b lam w t r5 r6 r7 r8 p S z X₀ Y₀ B₀ dx dy ddy w1 w2 w3)

end QSR.Integration.Ord.AxisField.Lower
