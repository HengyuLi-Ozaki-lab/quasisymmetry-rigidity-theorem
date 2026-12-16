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


theorem rateP {n t w ξ L J H A C D : K} {n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn : ResidueField O}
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
    Reduces O ((η*δ (resP n t w ξ L J H A C D)-(dotP n t w ξ L J H A C D))/η) (dirP n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hn := prn.val.nonzero hn₀
  have ht := prt.val.nonzero ht₀
  have pri : arg O η n⁻¹ n₀⁻¹ ((n-2)*n⁻¹) (-(n₀⁻¹^2*zn)) := by
    convert prn.inverse hn₀ using 1
    ring
  have pro := prt.inverse ht₀
  have poly := (((((arg.neg (arg.num 12 (prA.times prn))).add
    ((arg.neg (arg.num 40 prA)).add
    (arg.num 4 (prC.times prn)))).add
    (((arg.num 4 ((prD.times prn).times pro)).add
    (arg.neg (arg.num 448 ((prJ.times prL).times prn)))).add
    ((arg.neg (arg.num 32 ((prJ.times pri).times prt))).add
    (arg.num 32 ((prJ.times prn).times prw))))).add
    (((arg.neg (arg.num 24 (prJ.times prt))).add
    ((arg.neg (arg.num 5376 ((prn.times prL).times prL))).add
    (arg.num 64 ((prL.times pri).times prt)))).add
    (((arg.neg (arg.num 1856 (((prL.times prξ).times prn).times prn))).add
    (arg.neg (arg.num 4 ((prL.times prn).times prt)))).add
    ((arg.num 1664 ((prL.times prn).times prw)).add
    (arg.num 168 (prL.times prt)))))).add
    ((((arg.neg (arg.num 3360 (prL.times prw))).add
    ((arg.num 32 ((((pri.times pri).times pri).times prt).times prt)).add
    (arg.num 40 (((pri.times pri).times prt).times prt)))).add
    (((arg.neg (arg.num 240 (((prt.times prw).times pri).times pri))).add
    (arg.num 8 ((pri.times prt).times prt))).add
    ((arg.neg (arg.num 78 ((pri.times prt).times prw))).add
    (arg.num 4 (((prt.times prξ).times prn).times prn))))).add
    ((((arg.num 112 (((prw.times prξ).times prn).times prn)).add
    (arg.num 4 ((prn.times prt).times prw))).add
    ((arg.neg (arg.num 40 ((prn.times prt).times prξ))).add
    (arg.neg (arg.num 72 ((prn.times prw).times prw))))).add
    (((arg.neg (arg.num 5 (prt.times prt))).add
    (arg.num 42 (prt.times prw))).add
    ((arg.neg (arg.num 96 (prt.times prξ))).add
    (arg.num 240 (prw.times prw)))))))
  have big : Change O η (4*resP n t w ξ L J H A C D) (4*(dotP n t w ξ L J H A C D)) (4*dirP n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn) := by
    convert poly.rate using 1
    · unfold resP
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      ring
    · unfold dotP mu
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      linear_combination ((((((32*J*t)+((59392*L^2*(n⁻¹)*n^2)+(59392*L^2*n)))+((336*L*(n⁻¹)*n^2*t)+((-8224*L*(n⁻¹)*n^2*w)+(4064*L*(n⁻¹)*n*t))))+(((9280*L*(n⁻¹)*n*w)+((3072*L*(n⁻¹)*t)+(336*L*n*t)))+(((-8224*L*n*w)+(4000*L*t))+((9280*L*w)+(-96*(n⁻¹)^2*t^2)))))+((((-(n⁻¹)*n^2*t^2)+((-18*(n⁻¹)*n^2*t*w)+(280*(n⁻¹)*n^2*w^2)))+(((4*(n⁻¹)*n*t^2)+(-288*(n⁻¹)*n*t*w))+((-560*(n⁻¹)*n*w^2)+(4*(n⁻¹)*t^2))))+(((440*(n⁻¹)*t*w)+((-n*t^2)+(-18*n*t*w)))+(((280*n*w^2)+(-4*t^2))+((-210*t*w)+(-560*w^2)))))))*(mul_inv_cancel₀ hn)
    · unfold dirP
      simp only [Nat.cast_ofNat]
      ring
  exact Change.unscale 4 (by norm_num) big

end QSR.Integration.Ord.AxisField.Lower.ChainAW
