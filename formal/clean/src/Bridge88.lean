import Cap88
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K}

theorem vanish_six88 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (nx : X h ≠ 0)
    (s : Speed83 h O η τ) (sg : Reduces O γ 0)
    (slots : Cap84 O 6 6 (k h)⁻¹ (beta83 h) τ γ (symbol55 h r))
    {term : Term55} {side : Bool} (zero : read55 h r term = 0)
    (cert : check84 6 6 1 (runCode (.sub term (principal88 side))) = true) :
    Reduces O (γ * τ^6 * (if side then hz83 h 6 else vt83 h 6)) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨one,hr,vr⟩ := normalized84 h nx
  have val := principal_zero84 h r co st s sg slots zero cert
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have rh : read55 h r x88 = hor81 h 6 := rfl
  have rv : read55 h r y88 = ver81 h 6 := rfl
  have r0 : beta83 h * hor81 h 0 = 1 := (hr 0).trans one
  cases side
  · change Reduces O (beta83 h^2 * τ^6 * γ^1 * (2*(hor81 h 0 * -read55 h r y88))) 0 at val
    rw [rv,show beta83 h^2 * τ^6 * γ^1 * (2*(hor81 h 0 * -ver81 h 6)) =
      (γ * τ^6 * (beta83 h * ver81 h 6)) * (-2) * (beta83 h * hor81 h 0) by ring,
      r0,mul_one,vr] at val
    have q := val.div two.neg (by norm_num)
    rw [mul_div_cancel_right₀ _ (by norm_num),zero_div] at q
    exact q
  · change Reduces O (beta83 h^2 * τ^6 * γ^1 * (2*(hor81 h 0 * read55 h r x88))) 0 at val
    rw [rh,show beta83 h^2 * τ^6 * γ^1 * (2*(hor81 h 0 * hor81 h 6)) =
      (γ * τ^6 * (beta83 h * hor81 h 6)) * 2 * (beta83 h * hor81 h 0) by ring,
      r0,mul_one,hr] at val
    have q := val.div two (by norm_num)
    rw [mul_div_cancel_right₀ _ (by norm_num),zero_div] at q
    exact q

end QSR.Integration.Ord.AxisField.Lower
