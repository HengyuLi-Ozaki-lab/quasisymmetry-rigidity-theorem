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

theorem rateMoney (co : ConstantsIn O) (hn : n≠0) (ht : t≠0)
    (prn : Pair74 h O η 1 n ((2-n)*n)) (prt : Pair74 h O η 1 t (4*t))
    (prw : Pair74 h O η 1 w 0) (prξ : Pair74 h O η 1 ξ ((n-2)*ξ-mu n t w L/(4*n^2)))
    (prL : Pair74 h O η 1 L (-8*L)) (prJ : Pair74 h O η 1 J 0) (prH : Pair74 h O η 1 H 0)
    (prA : Pair74 h O η 1 A 0) (prC : Pair74 h O η 1 C 0) (prD : Pair74 h O η 1 D 0) :
    Pair74 h O η 1 (resP n t w ξ L J H A C D) (dotP n t w ξ L J H A C D) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have pri : Pair74 h O η 1 n⁻¹ ((n-2)*n⁻¹) := by
    convert rateInverse hn prn using 1
    ring
  have pro : Pair74 h O η 1 t⁻¹ (-4*t⁻¹) := rateInverse ht prt
  have big : Pair74 h O η 1 (4*resP n t w ξ L J H A C D) (4*dotP n t w ξ L J H A C D) := by
    convert (((((negPair74 (Pair74.num 12 (prA.times prn))).add
    ((negPair74 (Pair74.num 40 prA)).add
    (Pair74.num 4 (prC.times prn)))).add
    (((Pair74.num 4 ((prD.times prn).times pro)).add
    (negPair74 (Pair74.num 448 ((prJ.times prL).times prn)))).add
    ((negPair74 (Pair74.num 32 ((prJ.times pri).times prt))).add
    (Pair74.num 32 ((prJ.times prn).times prw))))).add
    (((negPair74 (Pair74.num 24 (prJ.times prt))).add
    ((negPair74 (Pair74.num 5376 ((prn.times prL).times prL))).add
    (Pair74.num 64 ((prL.times pri).times prt)))).add
    (((negPair74 (Pair74.num 1856 (((prL.times prξ).times prn).times prn))).add
    (negPair74 (Pair74.num 4 ((prL.times prn).times prt)))).add
    ((Pair74.num 1664 ((prL.times prn).times prw)).add
    (Pair74.num 168 (prL.times prt)))))).add
    ((((negPair74 (Pair74.num 3360 (prL.times prw))).add
    ((Pair74.num 32 ((((pri.times pri).times pri).times prt).times prt)).add
    (Pair74.num 40 (((pri.times pri).times prt).times prt)))).add
    (((negPair74 (Pair74.num 240 (((prt.times prw).times pri).times pri))).add
    (Pair74.num 8 ((pri.times prt).times prt))).add
    ((negPair74 (Pair74.num 78 ((pri.times prt).times prw))).add
    (Pair74.num 4 (((prt.times prξ).times prn).times prn))))).add
    ((((Pair74.num 112 (((prw.times prξ).times prn).times prn)).add
    (Pair74.num 4 ((prn.times prt).times prw))).add
    ((negPair74 (Pair74.num 40 ((prn.times prt).times prξ))).add
    (negPair74 (Pair74.num 72 ((prn.times prw).times prw))))).add
    (((negPair74 (Pair74.num 5 (prt.times prt))).add
    (Pair74.num 42 (prt.times prw))).add
    ((negPair74 (Pair74.num 96 (prt.times prξ))).add
    (Pair74.num 240 (prw.times prw))))))) using 1
    · unfold resP
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      ring
    · unfold dotP mu
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      linear_combination ((((((32*J*t)+((59392*L^2*(n⁻¹)*n^2)+(59392*L^2*n)))+((336*L*(n⁻¹)*n^2*t)+((-8224*L*(n⁻¹)*n^2*w)+(4064*L*(n⁻¹)*n*t))))+(((9280*L*(n⁻¹)*n*w)+((3072*L*(n⁻¹)*t)+(336*L*n*t)))+(((-8224*L*n*w)+(4000*L*t))+((9280*L*w)+(-96*(n⁻¹)^2*t^2)))))+((((-(n⁻¹)*n^2*t^2)+((-18*(n⁻¹)*n^2*t*w)+(280*(n⁻¹)*n^2*w^2)))+(((4*(n⁻¹)*n*t^2)+(-288*(n⁻¹)*n*t*w))+((-560*(n⁻¹)*n*w^2)+(4*(n⁻¹)*t^2))))+(((440*(n⁻¹)*t*w)+((-n*t^2)+(-18*n*t*w)))+(((280*n*w^2)+(-4*t^2))+((-210*t*w)+(-560*w^2)))))))*(mul_inv_cancel₀ hn)

  have d : Pair74 h O η 1 4 0 := by simpa using CubicI.pn h O η 4
  convert divPair79 big d (by norm_num) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.JointAR
