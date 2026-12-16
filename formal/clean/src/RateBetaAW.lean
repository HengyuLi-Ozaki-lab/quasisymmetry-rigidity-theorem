import ArgAW
import DirsAW
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ChainAW
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV


theorem rateBeta {n t w ξ L J H A C D : K} {n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn : ResidueField O}
    (co : ConstantsIn O) (hn₀ : n₀≠0) (ht₀ : t₀≠0)
    (prn : arg O η n n₀ ((2-n)*n) zn)
    (prt : arg O η t t₀ (4*t) tn)
    (prw : arg O η w w₀ 0 wn)
    (prξ : arg O η ξ ξ₀ ((n-2)*ξ-mu n t w L/(4*n^2)) ξn)
    (prL : arg O η L L₀ (-8*L) ln)
    (prJ : arg O η J J₀ 0 0)
    (prH : arg O η H H₀ 0 0)
    (prA : arg O η A A₀ 0 0)
    (prC : arg O η C C₀ 0 cn)
    (prD : arg O η D D₀ 0 dn) :
    Reduces O ((η*δ (beta n t w ξ L J H A C D)-(dotBeta n t w ξ L J H A C D))/η) (dirBeta n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hn := prn.val.nonzero hn₀
  have ht := prt.val.nonzero ht₀
  have pri : arg O η n⁻¹ n₀⁻¹ ((n-2)*n⁻¹) (-(n₀⁻¹^2*zn)) := by
    convert prn.inverse hn₀ using 1
    ring
  have pro := prt.inverse ht₀
  have poly := (((((((arg.neg (arg.num 176 (prA.times pri))).add
    (arg.neg (arg.num 88 prA))).add
    ((arg.num 32 (prC.times pri)).add
    (arg.num 8 prC))).add
    (((arg.neg (arg.num 24 (prD.times pro))).add
    (arg.neg (arg.num 64 ((pri.times prH).times prH)))).add
    ((arg.num 32 (prH.times prH)).add
    (arg.neg (arg.num 128 ((prH.times prJ).times pri)))))).add
    ((((arg.num 64 (prH.times prJ)).add
    (arg.neg (arg.num 1536 ((prH.times prL).times pri)))).add
    ((arg.num 768 (prH.times prL)).add
    (arg.num 128 ((((prH.times prt).times pri).times pri).times pri)))).add
    (((arg.num 96 (((prH.times prt).times pri).times pri)).add
    (arg.neg (arg.num 960 (((prH.times prw).times pri).times pri)))).add
    ((arg.neg (arg.num 96 ((prH.times pri).times prt))).add
    (arg.num 672 ((prH.times pri).times prw)))))).add
    (((((arg.num 192 ((prH.times prn).times prξ)).add
    (arg.num 8 (prH.times prt))).add
    ((arg.neg (arg.num 96 (prH.times prw))).add
    (arg.neg (arg.num 384 (prH.times prξ))))).add
    (((arg.neg (arg.num 128 ((pri.times prJ).times prJ))).add
    (arg.neg (arg.num 2560 ((prJ.times prL).times pri)))).add
    ((arg.num 128 (prJ.times prL)).add
    (arg.num 192 ((((prJ.times prt).times pri).times pri).times pri))))).add
    ((((arg.num 192 (((prJ.times prt).times pri).times pri)).add
    (arg.neg (arg.num 1600 (((prJ.times prw).times pri).times pri)))).add
    ((arg.neg (arg.num 96 ((prJ.times pri).times prt))).add
    (arg.num 512 ((prJ.times pri).times prw)))).add
    (((arg.neg (arg.num 64 ((prJ.times prn).times prξ))).add
    (arg.neg (arg.num 40 (prJ.times prt)))).add
    ((arg.num 272 (prJ.times prw)).add
    ((arg.neg (arg.num 640 (prJ.times prξ))).add
    (arg.neg (arg.num 12288 ((pri.times prL).times prL))))))))).add
    ((((((arg.num 1536 (prL.times prL)).add
    (arg.neg (arg.num 768 ((((prL.times prt).times pri).times pri).times pri)))).add
    ((arg.num 2752 (((prL.times prt).times pri).times pri)).add
    (arg.neg (arg.num 15360 (((prL.times prw).times pri).times pri))))).add
    (((arg.neg (arg.num 464 ((prL.times pri).times prt))).add
    (arg.num 7616 ((prL.times pri).times prw))).add
    ((arg.neg (arg.num 384 ((prL.times prn).times prξ))).add
    (arg.neg (arg.num 952 (prL.times prt)))))).add
    ((((arg.num 2624 (prL.times prw)).add
    (arg.neg (arg.num 6144 (prL.times prξ)))).add
    ((arg.num 256 ((((((pri.times pri).times pri).times pri).times pri).times prt).times prt)).add
    (arg.neg (arg.num 104 (((((pri.times pri).times pri).times pri).times prt).times prt))))).add
    (((arg.neg (arg.num 480 (((((prt.times prw).times pri).times pri).times pri).times pri))).add
    (arg.neg (arg.num 112 ((((pri.times pri).times pri).times prt).times prt)))).add
    ((arg.num 1352 ((((prt.times prw).times pri).times pri).times pri)).add
    ((arg.neg (arg.num 4800 ((((pri.times pri).times pri).times prw).times prw))).add
    (arg.num 94 (((pri.times pri).times prt).times prt))))))).add
    (((((arg.neg (arg.num 1068 (((prt.times prw).times pri).times pri))).add
    (arg.neg (arg.num 192 (((prt.times prξ).times pri).times pri)))).add
    ((arg.num 4160 (((pri.times pri).times prw).times prw)).add
    (arg.num 26 ((pri.times prt).times prt)))).add
    (((arg.neg (arg.num 362 ((pri.times prt).times prw))).add
    (arg.num 912 ((pri.times prt).times prξ))).add
    ((arg.num 1032 ((pri.times prw).times prw)).add
    (arg.neg (arg.num 3840 ((pri.times prw).times prξ)))))).add
    ((((arg.neg (arg.num 384 (((prn.times prn).times prξ).times prξ))).add
    (arg.neg (arg.num 144 ((prn.times prt).times prξ)))).add
    ((arg.num 848 ((prn.times prw).times prξ)).add
    (arg.neg (arg.num 768 ((prn.times prξ).times prξ))))).add
    (((arg.neg (arg.num 7 (prt.times prt))).add
    (arg.num 160 (prt.times prw))).add
    ((arg.num 8 (prt.times prξ)).add
    ((arg.neg (arg.num 668 (prw.times prw))).add
    (arg.num 704 (prw.times prξ)))))))))
  have big : Change O η (16*beta n t w ξ L J H A C D) (16*(dotBeta n t w ξ L J H A C D)) (16*dirBeta n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn) := by
    convert poly.rate using 1
    · unfold beta
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      ring
    · unfold dotBeta mu
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      linear_combination ((((((((176*A)+(-32*C))+((64*H^2)+(128*H*J)))+(((-6144*H*L*(n⁻¹)*n)+(12288*H*L*(n⁻¹)))+((-4608*H*L)+(-384*H*(n⁻¹)^2*t))))+((((-48*H*(n⁻¹)*n*t)+(480*H*(n⁻¹)*n*w))+((-384*H*(n⁻¹)*t)+(48*H*t)))+(((-192*H*w)+(128*J^2))+((2048*J*L*(n⁻¹)*n)+(20480*J*L*(n⁻¹))))))+(((((4608*J*L)+(-576*J*(n⁻¹)^2*t))+((16*J*(n⁻¹)*n*t)+(-160*J*(n⁻¹)*n*w)))+(((-128*J*(n⁻¹)*t)+(1920*J*(n⁻¹)*w))+((112*J*t)+(-672*J*w))))+((((12288*L^2*(n⁻¹)*n)+(196608*L^2*(n⁻¹)))+((24576*L^2)+(6144*L*(n⁻¹)^3*t)))+(((-26880*L*(n⁻¹)^2*t)+(122880*L*(n⁻¹)^2*w))+((24576*L*(n⁻¹)*n^2*ξ)+(4704*L*(n⁻¹)*n*t))))))+((((((-28096*L*(n⁻¹)*n*w)+(49152*L*(n⁻¹)*n*ξ))+((-3648*L*(n⁻¹)*t)+(-5248*L*(n⁻¹)*w)))+(((24576*L*n*ξ)+(5168*L*t))+((-35712*L*w)+(49152*L*ξ))))+((((-1280*(n⁻¹)^4*t^2)+(464*(n⁻¹)^3*t^2))+((1440*(n⁻¹)^3*t*w)+(108*(n⁻¹)^2*t^2)))+(((-816*(n⁻¹)^2*t*w)+(4800*(n⁻¹)^2*w^2))+((192*(n⁻¹)*n^2*t*ξ)+(-1920*(n⁻¹)*n^2*w*ξ)))))+(((((36*(n⁻¹)*n*t^2)+(-572*(n⁻¹)*n*t*w))+((1536*(n⁻¹)*n*t*ξ)+(2120*(n⁻¹)*n*w^2)))+(((26*(n⁻¹)*t^2)+(1428*(n⁻¹)*t*w))+((2880*(n⁻¹)*t*ξ)+(-10800*(n⁻¹)*w^2))))+((((7680*(n⁻¹)*w*ξ)+(192*n*t*ξ))+((-1920*n*w*ξ)+(10*t^2)))+(((-210*t*w)+(-288*t*ξ))+((1088*w^2)+(7680*w*ξ))))))))*(mul_inv_cancel₀ hn)
    · unfold dirBeta
      simp only [Nat.cast_ofNat]
      ring
  exact Change.unscale 16 (by norm_num) big

end QSR.Integration.Ord.AxisField.Lower.ChainAW
