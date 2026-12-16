import Jets0t
import Monic0t
import Scale0t
import Normal0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


theorem actual (r : Remaining) (rows : FieldRows h r) :
    let a : K := realInclusion m.a
    let c := q68 h
    let l : K := realInclusion m.lam
    let Y := mass h
    let D := δ Y
    let E := δ D
    let F := δ E
    let x := X h
    let d := δ x
    let f := δ d
    let p5 : K := realInclusion r.K₀
    let p6 : K := realInclusion (r.p₂ 0)
    let p7 : K := realInclusion (r.p₂ 1)
    let p8 : K := realInclusion (r.p₂ 2)
    let u := U₀ h
    full a c l p5 p6 p7 p8 u Y 1 x d f
      (vw D Y c u x) (pw D E Y c d u x) (qw D E F Y c d f u x)=0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  dsimp only
  rw [←readVW h,←readPW h,←readQW h]
  have hit := scale (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (V76 h) (δ (V76 h)) (δ (δ (V76 h)))
  rw [exactW1i h r rows,mul_zero,←mul_pow,mul_inv_cancel₀ nk,one_pow] at hit
  exact hit.symm

theorem actualNorm (r : Remaining) (rows : FieldRows h r) {r0 s0 : K}
    (e1 : δ (mass h) = K₀ h*r0) (e2 : δ (δ (mass h))=K₀ h*s0) :
    let a : K := realInclusion m.a
    let c := q68 h
    let l : K := realInclusion m.lam
    let Y := mass h
    let D := δ Y
    let E := δ D
    let F := δ E
    let x := X h
    let d := δ x
    let f := δ d
    let p5 : K := realInclusion r.K₀
    let p6 : K := realInclusion (r.p₂ 0)
    let p7 : K := realInclusion (r.p₂ 1)
    let p8 : K := realInclusion (r.p₂ 2)
    let u := U₀ h
    let R := Z₀ h
    R^3 + R^2*M1 Y a l r0 x + R*M2 Y a c d l p7 r0 s0 x +
      M3 D E F Y a c d f l p5 p6 p7 p8 u x = 0 := by
  intro a c l Y D E F x d f p5 p6 p7 p8 u R
  apply normEq (K₀ h) u R _ _ _ (pow_ne_zero 2 (inc_ne (curvature_nonzero h))) _ rfl
  exact (normal a c l p5 p6 p7 p8 u Y x d f D E F r0 s0 e1 e2).symm.trans (actual r rows)


end QSR.Integration.Ord.AxisField.Lower.Time0t

