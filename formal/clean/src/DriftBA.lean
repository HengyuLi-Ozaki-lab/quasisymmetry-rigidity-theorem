import FromAX
import ActualAY
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MotionBA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M ξ : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV ChainAW DiffAX

variable {z T x y P₀ x₀ y₀ u₀ v₀ α β K₁ d₁ g₁ : K}

theorem rateX (ne : η≠0) (de : δ η= -P₀)
    (ex : P₀= -2+η*x) (ey : η*δ P₀=η*y) : η*δ x=y+P₀*x := by
  have hp := congrArg δ ex
  rw [map_add,map_neg,Fast.derivative_numeral,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,de] at hp
  have dp : δ P₀=y := mul_left_cancel₀ ne ey
  rw [dp] at hp
  linear_combination -hp

theorem driftU (ne : η≠0) (de : δ η= -P₀)
    (ex : P₀= -2+η*x) (ey : η*δ P₀=η*y)
    (eu : x=x₀+η*u₀) (ev : y=y₀+η*v₀) :
    (η*δ (u₀-α)-(v₀-4*u₀-β)-(z-2)*K₁)/η =
      (2*x+x₀)*u₀-(η*δ x₀-(y₀-2*x₀)-η*d₁)/η^2
       -(η*δ α-(β+x₀^2-d₁-(z-2)*K₁))/η := by
  have dX := rateX ne de ex ey
  have e := congrArg δ eu
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,de] at e
  have d₂ := (div_eq_iff (pow_ne_zero 2 ne)).mp
    (rfl : (η*δ x₀-(y₀-2*x₀)-η*d₁)/η^2 = _)
  have da := (div_eq_iff ne).mp (rfl : (η*δ α-(β+x₀^2-d₁-(z-2)*K₁))/η = _)
  rw [div_eq_iff ne,map_sub]
  apply mul_left_cancel₀ ne
  linear_combination -η*e + dX - d₂ + (x+η*u₀)*ex + ev + (η*(x+x₀)-2)*eu - η*da

theorem driftGap (ne : η≠0) (de : δ η= -P₀)
    (ex : P₀= -2+η*x) (ey : η*δ P₀=η*y)
    (eu : x=x₀+η*u₀) (ev : y=y₀+η*v₀) :
    η*δ (η*δ P₀)/η =
      -6*T + 4*y - (-2+η*x)*(y₀-4*x₀)
      + η*(η*δ (v₀-4*u₀)-2*(-2+η*x)*(v₀-4*u₀)
        +(g₁+η*((η*δ (y₀-4*x₀)- -6*T-η*g₁)/η^2))) := by
  have dX := rateX ne de ex ey
  have es : y-4*x=y₀-4*x₀+η*(v₀-4*u₀) := by linear_combination ev-4*eu
  have e := congrArg δ es
  rw [map_sub,map_add,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,Fast.derivative_numeral,de] at e
  have d₂ := (div_eq_iff (pow_ne_zero 2 ne)).mp
    (rfl : (η*δ (y₀-4*x₀)- -6*T-η*g₁)/η^2 = _)
  rw [ey,mul_div_cancel_left₀ _ ne,Derivation.leibniz,smul_eq_mul,smul_eq_mul,de,←ex]
  linear_combination η*e+4*dX+d₂-P₀*es

end QSR.Integration.Ord.AxisField.Lower.MotionBA
