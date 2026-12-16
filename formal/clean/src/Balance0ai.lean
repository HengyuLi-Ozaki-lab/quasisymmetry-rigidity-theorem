import Scale0ai

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 230000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t z : K} {n : ℕ} {ι ξ T J d v C D : ResidueField O}
open EndW0r Time0s Time0t

theorem Locus.balance (g : Locus h O e i ι ξ J d v) :
    Reduces O (e^2*Q h i) (v*(J-v)/(2*label g.co m.a)) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have na : label g.co m.a≠0 :=
    (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nak : realInclusion m.a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have ra : Reduces O (realInclusion m.a) (label g.co m.a) := g.co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have u := jetW1i h g.still g.me g.ne g.mz
    (show Reduces O (e*δ e/e) (-J) by rw [mul_div_cancel_left₀ _ g.ne];exact g.re) g.rz
  have hq : q68 h∈O := O.toSubring.mul_mem (g.co _) (g.co _)
  have small := smulW1f g.te (O.toSubring.mul_mem (as_member g.te) hq)
  have z := ((u.neg.sub (g.rz.pow 2)).sub small).div (two.mul ra) (mul_ne_zero (by norm_num) na)
  convert z using 1
  · rw [g.der]
    field_simp
    ring
  · congr 1
    ring

theorem Locus.faint (g : Locus h O e i ι ξ 1 d v) (hv : v=0 ∨ v=1) :
    Reduces O (e^2*Q h i) 0 := by
  have z := g.balance
  rcases hv with rfl|rfl
  · rwa [zero_mul,zero_div] at z
  rwa [sub_self,mul_zero,zero_div] at z

theorem Locus.na (g : Locus h O e i ι ξ J d v) : label g.co m.a≠0 :=
  (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
theorem Locus.ni (g : Locus h O e i ι ξ J d v) : ι≠0 := by
  intro n
  have z := g.sqi
  rw [n] at z
  norm_num at z

theorem Locus.real_pair (g : Locus h O e i ι ξ J d v)
    {ell qqv : ℝ} (h : label g.co ell^2-6*ι*label g.co qqv=0) : ell=0 ∧ qqv=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have sq := g.sqi
  have z : label g.co ell^4+36*label g.co qqv^2=0 := by
    linear_combination (label g.co ell^2+6*ι*label g.co qqv)*h+36*label g.co qqv^2*sq
  have e : (ell:ℂ)^4+36*(qqv:ℂ)^2=0 := by
    apply (putConstant g.co).injective
    rw [map_add,map_mul,map_ofNat,map_pow,map_pow,map_zero]
    exact z
  have t : ell^4+36*qqv^2=0 := by exact_mod_cast e
  have z1 : ell^4=0 := by nlinarith [sq_nonneg (ell^2),sq_nonneg qqv]
  have z2 : qqv^2=0 := by nlinarith
  constructor
  · by_contra bad;exact pow_ne_zero 4 bad z1
  · by_contra bad;exact pow_ne_zero 2 bad z2

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
