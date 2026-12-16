import ModelAR
import RestCAR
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

theorem modelC (hn : n≠0) (ht : t≠0) :
    
    Cx n * alpha n t w ξ L J H A C D + Cy n * (beta n t w ξ L J H A C D+4*alpha n t w ξ L J H A C D)
      + CR 0 n ξ (leadX n t w ξ L J) (leadY n t w ξ L J) t w L J H =
    FourthAQ.f n t w L J H A C D := by
  unfold Cx Cy CR alpha beta FourthAQ.f leadX leadY ax ay
  simp only [div_eq_mul_inv,mul_inv,←inv_pow,zero_mul,mul_zero,zero_add,add_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),zero_pow (by decide : (4:ℕ)≠0),
      zero_pow (by decide : (5:ℕ)≠0),zero_pow (by decide : (6:ℕ)≠0),zero_pow (by decide : (7:ℕ)≠0)]
  linear_combination ((((((((-50688*A*n)+(9216*C*n))+((-18432*H^2*n)+(-36864*H*J*n)))+(((-442368*H*L*n)+(36864*H*(n⁻¹)^2*n*t))+((46080*H*(n⁻¹)*n*t)+(-276480*H*(n⁻¹)*n*w))))+((((512*H*n^2*t)+(-9728*H*n*t))+((55296*H*n*w)+(-36864*J^2*n)))+(((-737280*J*L*n)+(55296*J*(n⁻¹)^2*n*t))+((-2048*J*(n⁻¹)*n^2*t)+((20480*J*(n⁻¹)*n*t)+(-460800*J*(n⁻¹)*n*w))))))+(((((-4608*J*n^2*t)+(10240*J*n^2*w))+((-59904*J*n*t)+(408576*J*n*w)))+(((-9216*J*t)+(-3538944*L^2*n))+((-221184*L*(n⁻¹)^2*n*t)+(-106496*L*(n⁻¹)*n^2*t))))+((((411648*L*(n⁻¹)*n*t)+(-4423680*L*(n⁻¹)*n*w))+((2048*L*n^3*t)+(-2048*L*n^2*t)))+(((122880*L*n^2*w)+(-585216*L*n*t))+((5050368*L*n*w)+((-110592*L*t)+(73728*(n⁻¹)^4*n*t^2)))))))+((((((12288*(n⁻¹)^3*n^2*t^2)+(4864*(n⁻¹)^3*n*t^2))+((-138240*(n⁻¹)^3*n*t*w)+(7936*(n⁻¹)^2*n^2*t^2)))+(((-76800*(n⁻¹)^2*n^2*t*w)+(41472*(n⁻¹)^2*n*t^2))+((-132864*(n⁻¹)^2*n*t*w)+(-1382400*(n⁻¹)^2*n*w^2))))+((((9216*(n⁻¹)^2*t^2)+(-20480*(n⁻¹)*n^3*t*ξ))+((1792*(n⁻¹)*n^2*t^2)+(-24832*(n⁻¹)*n^2*t*w)))+(((-159744*(n⁻¹)*n^2*t*ξ)+(76800*(n⁻¹)*n^2*w^2))+((39488*(n⁻¹)*n*t^2)+((-634752*(n⁻¹)*n*t*w)+(-55296*(n⁻¹)*n*t*ξ))))))+(((((3156480*(n⁻¹)*n*w^2)+(9216*(n⁻¹)*t^2))+((-69120*(n⁻¹)*t*w)+(-14336*n^3*t*ξ)))+(((153600*n^3*w*ξ)+(-960*n^2*t^2))+((13056*n^2*t*w)+(-184320*n^2*t*ξ))))+((((10240*n^2*w^2)+(1198080*n^2*w*ξ))+((-10304*n*t^2)+(241472*n*t*w)))+(((59904*n*t*ξ)+(-1204224*n*w^2))+((-1105920*n*w*ξ)+((-1792*t^2)+(6528*t*w)))))))))*(mul_inv_cancel₀ hn)

end QSR.Integration.Ord.AxisField.Lower.JointAR
