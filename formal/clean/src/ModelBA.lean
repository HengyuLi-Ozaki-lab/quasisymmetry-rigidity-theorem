import FromAX
import ActualAY
import ModelQAR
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

variable {z T x y P₀ x₀ y₀ u₀ v₀ α β K₁ b₀ g g₁ g₂ q₀ q₁ q₂ qR qM : K}

theorem driftZ (ne : η≠0) (eu : x=x₀+η*u₀)
    (cut : (q₁-q₀)/η =
      4*(η*δ (v₀-4*u₀)-2*(-2+η*x)*(v₀-4*u₀)+(g₁+η*g₂)-x*g)
      +16*v₀+Qx z*u₀+Qy z*v₀+qR)
    (model : 4*(b₀+4*β+g₁-x₀*g)+16*(β+4*α)+Qx z*α+Qy z*(β+4*α)+qM =
      q₂-16*K₁) :
    (η*δ (v₀-4*u₀-β)+2*z*(u₀-α)+(z+2)*(v₀-4*u₀-β)-4*K₁)/η =
      ((q₁-q₀-η*q₂)/η^2)/4+2*x*(v₀-4*u₀)-g₂+u₀*g-((qR-qM)/η)/4-(η*δ β-b₀)/η := by
  have d₃ := (div_eq_iff (pow_ne_zero 2 ne)).mp (rfl : (q₁-q₀-η*q₂)/η^2 = _)
  have dr := (div_eq_iff ne).mp (rfl : (qR-qM)/η = _)
  have db := (div_eq_iff ne).mp (rfl : (η*δ β-b₀)/η = _)
  rw [div_eq_iff ne] at cut
  unfold Qx Qy at cut model
  rw [div_eq_iff ne,map_sub]
  apply mul_left_cancel₀ (show 4*η ≠ 0 from mul_ne_zero (by norm_num) ne)
  linear_combination -cut - η*model + d₃ - η*dr - 4*η*db + 4*η*g*eu

theorem formQ (z t w ξ L J H A C D : K) (nz : z≠0) (nt : t≠0) :
    4*(dotBeta z t w ξ L J H A C D+4*beta z t w ξ L J H A C D
      + dGap z t w (4*z^2*ξ) L (leadX z t w ξ L J) (corrZ z t w ξ L)
        (corrW t w L A) (resP z t w ξ L J H A C D)
      - leadX z t w ξ L J*(leadY z t w ξ L J-4*leadX z t w ξ L J))
      + 16*(beta z t w ξ L J H A C D+4*alpha z t w ξ L J H A C D) +
    Qx z * alpha z t w ξ L J H A C D + Qy z * (beta z t w ξ L J H A C D+4*alpha z t w ξ L J H A C D)
      + QR 0 z ξ (leadX z t w ξ L J) (leadY z t w ξ L J) =
    obsQ z t w ξ L J H A C D-16*force z t w ξ L := by
  rw [modelQ z t w ξ L J H A C D nz nt]
  congr 1
  unfold force
  simp only [div_eq_mul_inv,mul_inv,←inv_pow]
  ring

end QSR.Integration.Ord.AxisField.Lower.MotionBA
