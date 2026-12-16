import CenterGn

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

theorem tangential (hx : X h=W h) (s : ℝ) : Pivot.g₁ m s=0 := by
  have nk := inc_ne (curvature_nonzero h)
  change δ (inc (curvature h))/inc (curvature h)=inc (scaled h) at hx
  rw [δ_inc,div_eq_iff nk,←map_mul] at hx
  have t := congrArg (value s) (inc_injective hx)
  rw [show D (curvature h)=lift (deriv (Pivot.k m)) _ from deriv_lift _,map_mul] at t
  change Complex.ofReal (deriv (Pivot.k m) s)=(Pivot.W m s:ℂ)* (Pivot.k m s:ℂ) at t
  rw [←Complex.ofReal_mul] at t
  unfold Pivot.g₁
  exact sub_eq_zero.mpr ((div_eq_iff (Pivot.positive h s).ne').mpr (Complex.ofReal_injective t))

theorem normal (ht : FaceZ.torque h=realInclusion m.lam/2-realInclusion m.a/(k h)^2)
    (s : ℝ) : Pivot.g₂ m s=0 := by
  have nk := inc_ne (curvature_nonzero h)
  have eq : inc ((2*torsion h-algebraMap ℂ R (m.lam:ℂ))*curvature h^2+
      2*algebraMap ℂ R (m.a:ℂ))=0 := by
    rw [map_add,map_mul,map_sub,map_mul,map_mul,map_pow,map_ofNat,inc.commutes,inc.commutes]
    change (2*FaceZ.torque h-realInclusion m.lam)*(inc (curvature h))^2+2*realInclusion m.a=0
    rw [ht]
    change (2*(realInclusion m.lam/2-realInclusion m.a/(inc (curvature h))^2)-_)*_+_=0
    field_simp
    ring
  rw [←map_zero inc] at eq
  have t := congrArg (value s) (inc_injective eq)
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,AlgHom.commutes,map_zero] at t
  have z : (2*Pivot.T m s-m.lam)*Pivot.k m s^2+2*m.a=0 := by
    apply Complex.ofReal_injective
    push_cast
    exact t
  have n := (Pivot.positive h s).ne'
  unfold Pivot.g₂
  field_simp
  linear_combination z

theorem exclude_two (ordinary : ∃ s, Pivot.Ordinary m s)
    (hx : X h=W h) (ht : FaceZ.torque h=realInclusion m.lam/2-realInclusion m.a/(k h)^2) :
    False := by
  obtain ⟨s,hs⟩ := ordinary
  exact (Pivot.singular_iff h s).mpr ⟨tangential hx s,normal ht s⟩ hs

end QSR.Integration.Ord.AxisField.Lower.BoundedGn
