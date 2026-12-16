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


theorem rateAlpha {n t w ξ L J H A C D : K} {n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn : ResidueField O}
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
    Reduces O ((η*δ (alpha n t w ξ L J H A C D)-(beta n t w ξ L J H A C D+(leadX n t w ξ L J)^2-dx n t w ξ L J H A C D-(n-2)*force n t w ξ L))/η) (dirAlpha n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hn := prn.val.nonzero hn₀
  have ht := prt.val.nonzero ht₀
  have pri : arg O η n⁻¹ n₀⁻¹ ((n-2)*n⁻¹) (-(n₀⁻¹^2*zn)) := by
    convert prn.inverse hn₀ using 1
    ring
  have pro := prt.inverse ht₀
  have poly := (((((((arg.num 176 (prA.times pri)).add
    (arg.neg (arg.num 8 prA))).add
    ((arg.neg (arg.num 32 (prC.times pri))).add
    (arg.num 8 prC))).add
    (((arg.num 24 (prD.times pro)).add
    (arg.num 64 ((pri.times prH).times prH))).add
    ((arg.neg (arg.num 32 (prH.times prH))).add
    (arg.num 128 ((prH.times prJ).times pri))))).add
    ((((arg.neg (arg.num 64 (prH.times prJ))).add
    (arg.num 1536 ((prH.times prL).times pri))).add
    ((arg.neg (arg.num 768 (prH.times prL))).add
    (arg.neg (arg.num 128 ((((prH.times prt).times pri).times pri).times pri))))).add
    (((arg.neg (arg.num 96 (((prH.times prt).times pri).times pri))).add
    (arg.num 960 (((prH.times prw).times pri).times pri))).add
    ((arg.num 96 ((prH.times pri).times prt)).add
    (arg.neg (arg.num 672 ((prH.times pri).times prw))))))).add
    (((((arg.neg (arg.num 192 ((prH.times prn).times prξ))).add
    (arg.neg (arg.num 8 (prH.times prt)))).add
    ((arg.num 96 (prH.times prw)).add
    (arg.num 384 (prH.times prξ)))).add
    (((arg.num 128 ((pri.times prJ).times prJ)).add
    (arg.neg (arg.num 64 (prJ.times prJ)))).add
    ((arg.num 2560 ((prJ.times prL).times pri)).add
    (arg.neg (arg.num 1408 (prJ.times prL)))))).add
    ((((arg.neg (arg.num 192 ((((prJ.times prt).times pri).times pri).times pri))).add
    (arg.neg (arg.num 96 (((prJ.times prt).times pri).times pri)))).add
    ((arg.num 1600 (((prJ.times prw).times pri).times pri)).add
    (arg.num 112 ((prJ.times pri).times prt)))).add
    (((arg.neg (arg.num 1312 ((prJ.times pri).times prw))).add
    (arg.neg (arg.num 256 ((prJ.times prn).times prξ)))).add
    ((arg.neg (arg.num 8 (prJ.times prt))).add
    ((arg.num 192 (prJ.times prw)).add
    (arg.num 640 (prJ.times prξ)))))))).add
    ((((((arg.num 12288 ((pri.times prL).times prL)).add
    (arg.neg (arg.num 7680 (prL.times prL)))).add
    ((arg.num 768 ((((prL.times prt).times pri).times pri).times pri)).add
    (arg.neg (arg.num 3136 (((prL.times prt).times pri).times pri))))).add
    (((arg.num 15360 (((prL.times prw).times pri).times pri)).add
    (arg.num 944 ((prL.times pri).times prt))).add
    ((arg.neg (arg.num 15296 ((prL.times pri).times prw))).add
    (arg.neg (arg.num 2688 ((prL.times prn).times prξ)))))).add
    ((((arg.num 456 (prL.times prt)).add
    (arg.num 3200 (prL.times prw))).add
    ((arg.num 6144 (prL.times prξ)).add
    (arg.neg (arg.num 256 ((((((pri.times pri).times pri).times pri).times pri).times prt).times prt))))).add
    (((arg.num 232 (((((pri.times pri).times pri).times pri).times prt).times prt)).add
    (arg.num 480 (((((prt.times prw).times pri).times pri).times pri).times pri))).add
    ((arg.num 140 ((((pri.times pri).times pri).times prt).times prt)).add
    (arg.neg (arg.num 1592 ((((prt.times prw).times pri).times pri).times pri))))))).add
    (((((arg.num 4800 ((((pri.times pri).times pri).times prw).times prw)).add
    (arg.neg (arg.num 54 (((pri.times pri).times prt).times prt)))).add
    ((arg.num 936 (((prt.times prw).times pri).times pri)).add
    (arg.num 192 (((prt.times prξ).times pri).times pri)))).add
    (((arg.neg (arg.num 6560 (((pri.times pri).times prw).times prw))).add
    (arg.neg (arg.num 5 ((pri.times prt).times prt)))).add
    ((arg.neg (arg.num 178 ((pri.times prt).times prw))).add
    (arg.neg (arg.num 1008 ((pri.times prt).times prξ)))))).add
    ((((arg.num 2608 ((pri.times prw).times prw)).add
    (arg.num 3840 ((pri.times prw).times prξ))).add
    ((arg.num 28 ((prn.times prt).times prξ)).add
    (arg.num 608 ((prn.times prw).times prξ)))).add
    (((arg.num 768 ((prn.times prξ).times prξ)).add
    (prt.times prw)).add
    ((arg.num 144 (prt.times prξ)).add
    ((arg.neg (arg.num 176 (prw.times prw))).add
    (arg.neg (arg.num 2624 (prw.times prξ))))))))))
  have big : Change O η (32*alpha n t w ξ L J H A C D) (32*(beta n t w ξ L J H A C D+(leadX n t w ξ L J)^2-dx n t w ξ L J H A C D-(n-2)*force n t w ξ L)) (32*dirAlpha n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn) := by
    convert poly.rate using 1
    · unfold alpha
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      ring
    · unfold beta dx slopeX moveR corrZ corrW leadX ax resP force mu
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      linear_combination ((((((((144*A*(n⁻¹)*n)+(480*A*(n⁻¹)))+((-32*A)+((-48*C*(n⁻¹)*n)+(-16*C))))+(((-48*D*(n⁻¹)*n*(t⁻¹))+(-48*D*(t⁻¹)))+((-64*H^2)+((-128*H*J)+(6144*H*L*(n⁻¹)*n)))))+((((-12288*H*L*(n⁻¹))+(4608*H*L))+((384*H*(n⁻¹)^2*t)+((48*H*(n⁻¹)*n*t)+(-480*H*(n⁻¹)*n*w))))+(((384*H*(n⁻¹)*t)+(-48*H*t))+((192*H*w)+((-128*J^2)+(13568*J*L*(n⁻¹)*n))))))+(((((-20480*J*L*(n⁻¹))+(11008*J*L))+((960*J*(n⁻¹)^2*t)+((64*J*(n⁻¹)*n*t)+(-1024*J*(n⁻¹)*n*w))))+(((704*J*(n⁻¹)*t)+(-320*J*(n⁻¹)*w))+((-48*J*t)+((288*J*w)+(150528*L^2*(n⁻¹)*n)))))+((((-196608*L^2*(n⁻¹))+(138240*L^2))+((-6144*L*(n⁻¹)^3*t)+((1024*L*(n⁻¹)^2*n^2*t)+(-4672*L*(n⁻¹)^2*n*t))))+(((30336*L*(n⁻¹)^2*t)+(-122880*L*(n⁻¹)^2*w))+((22272*L*(n⁻¹)*n^2*ξ)+((848*L*(n⁻¹)*n*t)+(-46144*L*(n⁻¹)*n*w)))))))+((((((-49152*L*(n⁻¹)*n*ξ)+(-4064*L*(n⁻¹)*t))+((137728*L*(n⁻¹)*w)+((34560*L*n*ξ)+(-96*L*t))))+(((-30848*L*w)+(-49152*L*ξ))+((896*(n⁻¹)^4*t^2)+((-128*(n⁻¹)^3*n*t^2)+(-872*(n⁻¹)^3*t^2)))))+((((1440*(n⁻¹)^3*t*w)+(256*(n⁻¹)^2*n^3*t*ξ))+((-52*(n⁻¹)^2*n^2*t*w)+((-1168*(n⁻¹)^2*n^2*t*ξ)+(-64*(n⁻¹)^2*n*t^2))))+(((884*(n⁻¹)^2*n*t*w)+(1056*(n⁻¹)^2*n*t*ξ))+((-132*(n⁻¹)^2*t^2)+((-648*(n⁻¹)^2*t*w)+(-4800*(n⁻¹)^2*w^2))))))+(((((208*(n⁻¹)*n^2*t*ξ)+(-1344*(n⁻¹)*n^2*w*ξ))+((-7*(n⁻¹)*n*t^2)+((-182*(n⁻¹)*n*t*w)+(-1168*(n⁻¹)*n*t*ξ))))+(((2384*(n⁻¹)*n*w^2)+(4800*(n⁻¹)*n*w*ξ))+((14*(n⁻¹)*t^2)+((-1288*(n⁻¹)*t*w)+(-1824*(n⁻¹)*t*ξ)))))+((((-560*(n⁻¹)*w^2)+(-7680*(n⁻¹)*w*ξ))+((768*n^2*ξ^2)+((304*n*t*ξ)+(-2304*n*w*ξ))))+(((-2*t^2)+(-4*t*w))+((560*t*ξ)+((-224*w^2)+(4800*w*ξ)))))))))*(mul_inv_cancel₀ hn)
    · unfold dirAlpha
      simp only [Nat.cast_ofNat]
      ring
  exact Change.unscale 32 (by norm_num) big

end QSR.Integration.Ord.AxisField.Lower.ChainAW
