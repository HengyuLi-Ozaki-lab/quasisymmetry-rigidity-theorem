import ModelAR
import RestQAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP

variable {F : Type} [_root_.Field F]
variable [CharZero F] (n t w ξ L J H A C D : F)

theorem modelQ (hn : n≠0) (ht : t≠0) :
    4*(dotBeta n t w ξ L J H A C D+4*beta n t w ξ L J H A C D
      + dGap n t w (4*n^2*ξ) L (leadX n t w ξ L J) (corrZ n t w ξ L)
        (corrW t w L A) (resP n t w ξ L J H A C D)
      - leadX n t w ξ L J*(leadY n t w ξ L J-4*leadX n t w ξ L J))
      + 16*(beta n t w ξ L J H A C D+4*alpha n t w ξ L J H A C D) +
    Qx n * alpha n t w ξ L J H A C D + Qy n * (beta n t w ξ L J H A C D+4*alpha n t w ξ L J H A C D)
      + QR 0 n ξ (leadX n t w ξ L J) (leadY n t w ξ L J) =
    obsQ n t w ξ L J H A C D-2*t*((41-16*n)*(19*(4*n^2*ξ+16*n*L-(1+2/n)*t+10*w)-16*n*w)-9*n*(n+1)*w)*(n⁻¹)^3/19 := by
  unfold Qx Qy QR alpha beta dotBeta dGap obsQ corrQ dMu corrZ corrW dotP resP resH mu leadX leadY ax ay
  simp only [div_eq_mul_inv,mul_inv,←inv_pow,zero_mul,mul_zero,zero_add,add_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),zero_pow (by decide : (4:ℕ)≠0),
      zero_pow (by decide : (5:ℕ)≠0),zero_pow (by decide : (6:ℕ)≠0),zero_pow (by decide : (7:ℕ)≠0)]
  linear_combination (((((((36*A)+(-12*C))+((-12*D*(t⁻¹))+(1344*J*L)))+(((-8*J*(n⁻¹)*t)+(-16*J*t))+((-56*J*w)+((16128*L^2)+(-512*L*(n⁻¹)^2*n*t)))))+((((288*L*(n⁻¹)^2*t)+(1536*L*(n⁻¹)*n^2*ξ))+((-1504*L*(n⁻¹)*t)+((3840*L*(n⁻¹)*w)+(7104*L*n*ξ))))+(((-68*L*t)+(-4992*L*w))+((112*(n⁻¹)^3*t^2)+((-128*(n⁻¹)^2*n^2*t*ξ)+(26*(n⁻¹)^2*n*t*w))))))+(((((264*(n⁻¹)^2*n*t*ξ)+(51*(n⁻¹)^2*t^2))+((-610*(n⁻¹)^2*t*w)+(96*(n⁻¹)*n^3*ξ^2)))+(((12*(n⁻¹)*n^2*t*ξ)+(-120*(n⁻¹)*n^2*w*ξ))+((-176*(n⁻¹)*n*t*ξ)+((480*(n⁻¹)*n*w*ξ)+(-(n⁻¹)*t^2)))))+((((37*(n⁻¹)*t*w)+(-24*(n⁻¹)*t*ξ))+((96*n^2*ξ^2)+((-52*n*t*ξ)+(144*n*w*ξ))))+(((-13*t^2/4)+(93*t*w/4))+((-200*t*ξ)+((271*w^2)+(1920*w*ξ))))))))*(mul_inv_cancel₀ hn)

end QSR.Integration.Ord.AxisField.Lower.JointAR
