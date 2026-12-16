import Data2m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {O : ValuationSubring K} {η : K}
  {w t : ResidueField O}

theorem profile2m_spec (co : ConstantsIn O) (s a b l p6 p7 p8 : ℂ)
    (hw : Pair74 h O η 1 w 0) (ht : Pair74 h O η 1 t (2*t)) (nt : t≠0) :
    let f := putConstant co
    let L := profile2m (f a) (f b) (f l) w (f p6) (f p7) (f p8) (f s)
    let R := profileB2m (f a) (f b) (f l) w (f p6) (f p7) (f p8) (f s)/t
    Pair74 h O η 1 L 0 ∧ Pair74 h O η 1 R (-2*R) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro f L R
  have c := Pair74.cst (h:=h) (η:=η) co
  have hv := subW1e ((c (a*b*(b*l+2*p6-9)-4*b^2*p8)).add
    ((c (b*l-4*p6-8*a*b*p8/s^2)).fixed (hw.fixed hw))) ((c (6*b*p7)).fixed hw)
  have hh := subW1e (c (s*b*l-4*s*p6-8*a*b*p8/s)) ((c (l^2+12*a*p7/s)).fixed hw)
  simp only [map_sub,map_add,map_pow,map_mul,map_div₀,map_ofNat,add_zero,sub_zero] at hv hh
  constructor
  · unfold L profile2m f
    convert hv using 1 <;> ring
  · have f0 := divW1e hh ht nt
    rw [zero_div,mul_div_cancel_right₀ _ nt] at f0
    unfold R profileB2m f
    simp only [div_eq_mul_inv] at f0 ⊢
    convert f0 using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
