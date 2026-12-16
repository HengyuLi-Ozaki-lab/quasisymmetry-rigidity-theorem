import Row2aa
import Value2aa
import Jets2aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Force2aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

/-- The first correction in the unshifted W2z chart.  In the notation I = −s/2
    this is 1024 I/t³ − 16. -/
theorem actual (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n=2) :
    Reduces O (First2z.forcing h s) (2048*putConstant co (-s/4)/t^3-16) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  obtain ⟨z,rz,nz,zt,f,d,j⟩ := transfer g face data pole hp hq hn mz
  have raw := row r rows co st g hw hu face data mz (as_member rz)
  have rp := face.curvature
  rw [hp] at rp
  have ha : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have corr := move ha face.speed hw rp f (co.specialize s) rz d j
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have factor := (four.mul face.speed).mul (rz.pow 2)
  have nf : 4*t*z^2 ≠0 := mul_ne_zero (mul_ne_zero (by norm_num) face.nt) (pow_ne_zero 2 nz)
  have num := raw.sub corr
  rw [P,add_sub_cancel_right,zero_sub] at num
  have red := num.div factor nf
  rw [mul_div_cancel_left₀ _ (factor.nonzero nf)] at red
  have sq : (putConstant co s)^2 = -4*(putConstant co (m.a:ℂ))^2 := by
    rw [←map_pow,data.sq,map_mul,map_neg,map_ofNat,map_pow]
  rw [compute _ _ _ _ _ sq zt face.nt nz] at red
  rw [map_div₀,map_neg,map_ofNat]
  exact red

end QSR.Integration.Ord.AxisField.Lower.Force2aa
