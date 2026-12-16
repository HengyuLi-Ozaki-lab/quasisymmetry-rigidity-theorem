import ModelAR
import RestBAR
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

theorem modelB (hn : n≠0) (ht : t≠0) :
    
    Bx n * alpha n t w ξ L J H A C D + By n * (beta n t w ξ L J H A C D+4*alpha n t w ξ L J H A C D)
      + BR 0 n ξ (leadX n t w ξ L J) (leadY n t w ξ L J) =
    obsB n t w ξ L J H A C D := by
  unfold Bx By BR alpha beta obsB corrB resG MixedAK.h0 dm qu obsQ corrQ dMu corrZ corrW dotP resP resH mu leadX leadY ax ay
  simp only [div_eq_mul_inv,mul_inv,←inv_pow,zero_mul,mul_zero,zero_add,add_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),zero_pow (by decide : (4:ℕ)≠0),
      zero_pow (by decide : (5:ℕ)≠0),zero_pow (by decide : (6:ℕ)≠0),zero_pow (by decide : (7:ℕ)≠0)]
  linear_combination (((((((-264*A)+((48*C)+(-96*H^2)))+(((-192*H*J)+(-2304*H*L))+((192*H*(n⁻¹)^2*t)+(144*H*(n⁻¹)*t))))+(((-1440*H*(n⁻¹)*w)+((-144*H*t)+(1008*H*w)))+(((-192*J^2)+(-3840*J*L))+((288*J*(n⁻¹)^2*t)+(-8*J*(n⁻¹)*n*t)))))+((((32*J*(n⁻¹)*t)+((-2400*J*(n⁻¹)*w)+(-16*J*n*t)))+(((40*J*n*w)+(-848*J*t/3))+((2688*J*w)+(-18432*L^2))))+((((-1152*L*(n⁻¹)^2*t)+(-352*L*(n⁻¹)*n*t))+((800*L*(n⁻¹)*t)+(-23040*L*(n⁻¹)*w)))+(((-80*L*n*t)+(-11720*L*t/3))+((36384*L*w)+(384*(n⁻¹)^4*t^2))))))+(((((48*(n⁻¹)^3*n*t^2)+((-28*(n⁻¹)^3*t^2)+(-720*(n⁻¹)^3*t*w)))+(((27*(n⁻¹)^2*n*t^2)+(-300*(n⁻¹)^2*n*t*w))+((32*(n⁻¹)^2*t^2/3)+(108*(n⁻¹)^2*t*w))))+(((-7200*(n⁻¹)^2*w^2)+((-80*(n⁻¹)*n^2*t*ξ)+(4*(n⁻¹)*n*t^2)))+(((-69*(n⁻¹)*n*t*w)+(-576*(n⁻¹)*n*t*ξ))+((300*(n⁻¹)*n*w^2)+(208*(n⁻¹)*t^2/3)))))+((((-5770*(n⁻¹)*t*w/3)+((-288*(n⁻¹)*t*ξ)+(13440*(n⁻¹)*w^2)))+(((-52*n^2*t*ξ)+(600*n^2*w*ξ))+((-13*n*t^2/4)+(141*n*t*w/4))))+((((-600*n*t*ξ)+(55*n*w^2))+((4320*n*w*ξ)+(-148*t^2/3)))+(((1073*t*w)+(312*t*ξ))+((-5342*w^2)+(-5760*w*ξ))))))))*(mul_inv_cancel₀ hn)

end QSR.Integration.Ord.AxisField.Lower.JointAR
