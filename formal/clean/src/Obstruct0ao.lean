import Cert0ao
import Jet0ao
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0ao
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}

variable {z : K} {r : ℝ}

theorem Exact.obstruct (g : Exact h z r) (s : Remaining) (rows : FieldRows h s) :
    let Y := mass h
    let a := realInclusion m.a
    let c := q68 h
    let l := realInclusion m.lam
    let R := realInclusion r
    let p5 := realInclusion s.K₀
    let p6 := realInclusion (s.p₂ 0)
    let p7 := realInclusion (s.p₂ 1)
    let p8 := realInclusion (s.p₂ 2)
    4*a^2*z^2 + U₀ h*(z*first Y a l p7 R z + U₀ h*second Y a c l p5 p6 p7 p8 R z (U₀ h))=0 := by
  have hit := Time0t.actual s rows
  dsimp only at hit
  rw [←readVW h,←readPW h,←readQW h,normalized,g.xu,g.xd,g.v,
    ←mul_assoc (U₀ h) (U₀ h),←sq (U₀ h),g.p,
    ←mul_assoc (U₀ h^2) (U₀ h),←pow_succ,g.q,g.dy] at hit
  have nu : U₀ h≠0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  have rel := cert (realInclusion m.a) (q68 h) (realInclusion m.lam)
    (realInclusion s.K₀) (realInclusion (s.p₂ 0)) (realInclusion (s.p₂ 1))
    (realInclusion (s.p₂ 2)) (U₀ h) (mass h) (realInclusion r) z (δ (δ (X h)))
  have v := conic h
  rw [g.pn] at v
  dsimp only at rel
  rw [hit,mul_zero,sub_eq_zero.mpr v,mul_zero,add_zero] at rel
  exact (mul_eq_zero.mp rel.symm).resolve_left (pow_ne_zero 2 nu)

end QSR.Integration.Ord.AxisField.Lower.Finite0ao
