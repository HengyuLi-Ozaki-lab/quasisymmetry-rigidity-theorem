import RateAR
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


variable {ξ L J H A C D : ResidueField O}

theorem rateSlope (co : ConstantsIn O) (hn : n≠0) (ht : t≠0)
    (prn : Pair74 h O η 1 n ((2-n)*n)) (prt : Pair74 h O η 1 t (4*t))
    (prw : Pair74 h O η 1 w 0) (prξ : Pair74 h O η 1 ξ ((n-2)*ξ-mu n t w L/(4*n^2)))
    (prL : Pair74 h O η 1 L (-8*L)) (prJ : Pair74 h O η 1 J 0) (prH : Pair74 h O η 1 H 0)
    (prA : Pair74 h O η 1 A 0) (prC : Pair74 h O η 1 C 0) (prD : Pair74 h O η 1 D 0) :
    Pair74 h O η 1 (beta n t w ξ L J H A C D) (dotBeta n t w ξ L J H A C D) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have pri : Pair74 h O η 1 n⁻¹ ((n-2)*n⁻¹) := by
    convert rateInverse hn prn using 1
    ring
  have pro : Pair74 h O η 1 t⁻¹ (-4*t⁻¹) := rateInverse ht prt
  have big : Pair74 h O η 1 (16*beta n t w ξ L J H A C D) (16*dotBeta n t w ξ L J H A C D) := by
    convert (((((((negPair74 (Pair74.num 176 (prA.times pri))).add
    (negPair74 (Pair74.num 88 prA))).add
    ((Pair74.num 32 (prC.times pri)).add
    (Pair74.num 8 prC))).add
    (((negPair74 (Pair74.num 24 (prD.times pro))).add
    (negPair74 (Pair74.num 64 ((pri.times prH).times prH)))).add
    ((Pair74.num 32 (prH.times prH)).add
    (negPair74 (Pair74.num 128 ((prH.times prJ).times pri)))))).add
    ((((Pair74.num 64 (prH.times prJ)).add
    (negPair74 (Pair74.num 1536 ((prH.times prL).times pri)))).add
    ((Pair74.num 768 (prH.times prL)).add
    (Pair74.num 128 ((((prH.times prt).times pri).times pri).times pri)))).add
    (((Pair74.num 96 (((prH.times prt).times pri).times pri)).add
    (negPair74 (Pair74.num 960 (((prH.times prw).times pri).times pri)))).add
    ((negPair74 (Pair74.num 96 ((prH.times pri).times prt))).add
    (Pair74.num 672 ((prH.times pri).times prw)))))).add
    (((((Pair74.num 192 ((prH.times prn).times prξ)).add
    (Pair74.num 8 (prH.times prt))).add
    ((negPair74 (Pair74.num 96 (prH.times prw))).add
    (negPair74 (Pair74.num 384 (prH.times prξ))))).add
    (((negPair74 (Pair74.num 128 ((pri.times prJ).times prJ))).add
    (negPair74 (Pair74.num 2560 ((prJ.times prL).times pri)))).add
    ((Pair74.num 128 (prJ.times prL)).add
    (Pair74.num 192 ((((prJ.times prt).times pri).times pri).times pri))))).add
    ((((Pair74.num 192 (((prJ.times prt).times pri).times pri)).add
    (negPair74 (Pair74.num 1600 (((prJ.times prw).times pri).times pri)))).add
    ((negPair74 (Pair74.num 96 ((prJ.times pri).times prt))).add
    (Pair74.num 512 ((prJ.times pri).times prw)))).add
    (((negPair74 (Pair74.num 64 ((prJ.times prn).times prξ))).add
    (negPair74 (Pair74.num 40 (prJ.times prt)))).add
    ((Pair74.num 272 (prJ.times prw)).add
    ((negPair74 (Pair74.num 640 (prJ.times prξ))).add
    (negPair74 (Pair74.num 12288 ((pri.times prL).times prL))))))))).add
    ((((((Pair74.num 1536 (prL.times prL)).add
    (negPair74 (Pair74.num 768 ((((prL.times prt).times pri).times pri).times pri)))).add
    ((Pair74.num 2752 (((prL.times prt).times pri).times pri)).add
    (negPair74 (Pair74.num 15360 (((prL.times prw).times pri).times pri))))).add
    (((negPair74 (Pair74.num 464 ((prL.times pri).times prt))).add
    (Pair74.num 7616 ((prL.times pri).times prw))).add
    ((negPair74 (Pair74.num 384 ((prL.times prn).times prξ))).add
    (negPair74 (Pair74.num 952 (prL.times prt)))))).add
    ((((Pair74.num 2624 (prL.times prw)).add
    (negPair74 (Pair74.num 6144 (prL.times prξ)))).add
    ((Pair74.num 256 ((((((pri.times pri).times pri).times pri).times pri).times prt).times prt)).add
    (negPair74 (Pair74.num 104 (((((pri.times pri).times pri).times pri).times prt).times prt))))).add
    (((negPair74 (Pair74.num 480 (((((prt.times prw).times pri).times pri).times pri).times pri))).add
    (negPair74 (Pair74.num 112 ((((pri.times pri).times pri).times prt).times prt)))).add
    ((Pair74.num 1352 ((((prt.times prw).times pri).times pri).times pri)).add
    ((negPair74 (Pair74.num 4800 ((((pri.times pri).times pri).times prw).times prw))).add
    (Pair74.num 94 (((pri.times pri).times prt).times prt))))))).add
    (((((negPair74 (Pair74.num 1068 (((prt.times prw).times pri).times pri))).add
    (negPair74 (Pair74.num 192 (((prt.times prξ).times pri).times pri)))).add
    ((Pair74.num 4160 (((pri.times pri).times prw).times prw)).add
    (Pair74.num 26 ((pri.times prt).times prt)))).add
    (((negPair74 (Pair74.num 362 ((pri.times prt).times prw))).add
    (Pair74.num 912 ((pri.times prt).times prξ))).add
    ((Pair74.num 1032 ((pri.times prw).times prw)).add
    (negPair74 (Pair74.num 3840 ((pri.times prw).times prξ)))))).add
    ((((negPair74 (Pair74.num 384 (((prn.times prn).times prξ).times prξ))).add
    (negPair74 (Pair74.num 144 ((prn.times prt).times prξ)))).add
    ((Pair74.num 848 ((prn.times prw).times prξ)).add
    (negPair74 (Pair74.num 768 ((prn.times prξ).times prξ))))).add
    (((negPair74 (Pair74.num 7 (prt.times prt))).add
    (Pair74.num 160 (prt.times prw))).add
    ((Pair74.num 8 (prt.times prξ)).add
    ((negPair74 (Pair74.num 668 (prw.times prw))).add
    (Pair74.num 704 (prw.times prξ))))))))) using 1
    · unfold beta
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      ring
    · unfold dotBeta mu
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      linear_combination ((((((((176*A)+(-32*C))+((64*H^2)+(128*H*J)))+(((-6144*H*L*(n⁻¹)*n)+(12288*H*L*(n⁻¹)))+((-4608*H*L)+(-384*H*(n⁻¹)^2*t))))+((((-48*H*(n⁻¹)*n*t)+(480*H*(n⁻¹)*n*w))+((-384*H*(n⁻¹)*t)+(48*H*t)))+(((-192*H*w)+(128*J^2))+((2048*J*L*(n⁻¹)*n)+(20480*J*L*(n⁻¹))))))+(((((4608*J*L)+(-576*J*(n⁻¹)^2*t))+((16*J*(n⁻¹)*n*t)+(-160*J*(n⁻¹)*n*w)))+(((-128*J*(n⁻¹)*t)+(1920*J*(n⁻¹)*w))+((112*J*t)+(-672*J*w))))+((((12288*L^2*(n⁻¹)*n)+(196608*L^2*(n⁻¹)))+((24576*L^2)+(6144*L*(n⁻¹)^3*t)))+(((-26880*L*(n⁻¹)^2*t)+(122880*L*(n⁻¹)^2*w))+((24576*L*(n⁻¹)*n^2*ξ)+(4704*L*(n⁻¹)*n*t))))))+((((((-28096*L*(n⁻¹)*n*w)+(49152*L*(n⁻¹)*n*ξ))+((-3648*L*(n⁻¹)*t)+(-5248*L*(n⁻¹)*w)))+(((24576*L*n*ξ)+(5168*L*t))+((-35712*L*w)+(49152*L*ξ))))+((((-1280*(n⁻¹)^4*t^2)+(464*(n⁻¹)^3*t^2))+((1440*(n⁻¹)^3*t*w)+(108*(n⁻¹)^2*t^2)))+(((-816*(n⁻¹)^2*t*w)+(4800*(n⁻¹)^2*w^2))+((192*(n⁻¹)*n^2*t*ξ)+(-1920*(n⁻¹)*n^2*w*ξ)))))+(((((36*(n⁻¹)*n*t^2)+(-572*(n⁻¹)*n*t*w))+((1536*(n⁻¹)*n*t*ξ)+(2120*(n⁻¹)*n*w^2)))+(((26*(n⁻¹)*t^2)+(1428*(n⁻¹)*t*w))+((2880*(n⁻¹)*t*ξ)+(-10800*(n⁻¹)*w^2))))+((((7680*(n⁻¹)*w*ξ)+(192*n*t*ξ))+((-1920*n*w*ξ)+(10*t^2)))+(((-210*t*w)+(-288*t*ξ))+((1088*w^2)+(7680*w*ξ))))))))*(mul_inv_cancel₀ hn)

  have d : Pair74 h O η 1 16 0 := by simpa using CubicI.pn h O η 16
  convert divPair79 big d (by norm_num) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.JointAR
