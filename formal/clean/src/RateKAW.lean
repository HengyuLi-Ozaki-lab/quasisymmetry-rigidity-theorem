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


theorem rateK {n t w ξ L J H A C D : K} {n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn : ResidueField O}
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
    Reduces O ((η*δ (force n t w ξ L)-(4*force n t w ξ L+(n-2)*factorK n t w ξ L))/η) (dirK n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hn := prn.val.nonzero hn₀
  have ht := prt.val.nonzero ht₀
  have pri : arg O η n⁻¹ n₀⁻¹ ((n-2)*n⁻¹) (-(n₀⁻¹^2*zn)) := by
    convert prn.inverse hn₀ using 1
    ring
  have pro := prt.inverse ht₀
  have poly := ((((arg.num 656 (((prL.times prt).times pri).times pri)).add
    (arg.neg (arg.num 256 ((prL.times pri).times prt)))).add
    ((arg.neg (arg.num 82 (((((pri.times pri).times pri).times pri).times prt).times prt))).add
    ((arg.neg (arg.num 9 ((((pri.times pri).times pri).times prt).times prt))).add
    (arg.num 410 ((((prt.times prw).times pri).times pri).times pri))))).add
    (((arg.num 16 (((pri.times pri).times prt).times prt)).add
    (arg.neg (arg.num 195 (((prt.times prw).times pri).times pri)))).add
    ((arg.num 13 ((pri.times prt).times prw)).add
    ((arg.num 164 ((pri.times prt).times prξ)).add
    (arg.neg (arg.num 64 (prt.times prξ)))))))
  have big : Change O η (8*force n t w ξ L) (8*(4*force n t w ξ L+(n-2)*factorK n t w ξ L)) (8*dirK n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ zn tn wn ξn ln cn dn) := by
    convert poly.rate using 1
    · unfold force
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      linear_combination (((((-256*L*(n⁻¹)^2*n*t)+((656*L*(n⁻¹)^2*t)+(-256*L*(n⁻¹)*t)))+((32*(n⁻¹)^3*t^2)+((-64*(n⁻¹)^2*n^2*t*ξ)+(13*(n⁻¹)^2*n*t*w))))+(((164*(n⁻¹)^2*n*t*ξ)+((16*(n⁻¹)^2*t^2)+(-195*(n⁻¹)^2*t*w)))+(((-64*(n⁻¹)*n*t*ξ)+(13*(n⁻¹)*t*w))+((164*(n⁻¹)*t*ξ)+(-64*t*ξ))))))*(mul_inv_cancel₀ hn)
    · unfold factorK force mu
      simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv,←inv_pow]
      linear_combination ((((((-512*L*(n⁻¹)^2*n^2*t)+(1312*L*(n⁻¹)^2*n*t))+((-5248*L*(n⁻¹)^2*t)+(-256*L*(n⁻¹)*n*t)))+(((1536*L*(n⁻¹)*t)+(64*(n⁻¹)^3*n*t^2))+((164*(n⁻¹)^3*t^2)+((-128*(n⁻¹)^2*n^3*t*ξ)+(26*(n⁻¹)^2*n^2*t*w)))))+((((328*(n⁻¹)^2*n^2*t*ξ)+(32*(n⁻¹)^2*n*t^2))+((-390*(n⁻¹)^2*n*t*w)+((-64*(n⁻¹)^2*t^2)+(-64*(n⁻¹)*n^2*t*ξ))))+(((13*(n⁻¹)*n*t*w)+(200*(n⁻¹)*n*t*ξ))+((26*(n⁻¹)*t*w)+((-64*n*t*ξ)+(-128*t*ξ)))))))*(mul_inv_cancel₀ hn)
    · unfold dirK
      simp only [Nat.cast_ofNat]
      ring
  exact Change.unscale 8 (by norm_num) big

end QSR.Integration.Ord.AxisField.Lower.ChainAW
