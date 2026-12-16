import CutR20af
import Rates0af
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Small0af
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
theorem rowR2_unfold (h : Ready u m) (r : Remaining) (i : K) :
    rowR2 h r i=(((4*(realInclusion m.a))*(δ (X h)))*((k h)^10))+i*(((((((((-32)*(realInclusion m.a))*(δ (X h)))*(δ (Vt h i)))*((k h)^8))+(((((32*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(X h)))-((((16*(realInclusion m.a))*(δ (δ (X h))))*((k h)^8))*(Vt h i)))+((((32*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((X h)^2)))-((((16*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(X h))) := by
  have z : rowR2 h r i = (((((4:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((k h)^10))+i*(((((((((-((32:ℕ):K))*(realInclusion m.a))*(δ (X h)))*(δ (Vt h i)))*((k h)^8))+(((((((32:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(X h)))-((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (X h))))*((k h)^8))*(Vt h i)))+((((((32:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((X h)^2)))-((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(X h))) := rfl
  simpa only [Nat.cast_zero,Nat.cast_ofNat] using z

theorem rowR2_resize {F : Type} [Field F] (e i u0 u2 u42 u43 u44 u52 u53 u54 : F) (ne : e≠0) (nk : u0≠0) :
    u0^(-6:ℤ)*(e*u0⁻¹^2)^2*((((4*u2)*u43)*(u0^10))+i*(((((((((-32)*u2)*u43)*u53)*(u0^8))+(((((32*u2)*u43)*(u0^8))*u52)*u42))-((((16*u2)*u44)*(u0^8))*u52))+((((32*u2)*u53)*(u0^8))*(u42^2)))-((((16*u2)*u54)*(u0^8))*u42)))=(((4*u2)*(e*e^1*u43))*(1^10))+i*(((((((((-32)*u2)*(e*e^1*u43))*((e*u0^2)⁻¹*e^1*u53))*(1^8))+(((((32*u2)*(e*e^1*u43))*(1^8))*((e*u0^2)⁻¹*e^0*u52))*(e*e^0*u42)))-((((16*u2)*(e*e^2*u44))*(1^8))*((e*u0^2)⁻¹*e^0*u52)))+((((32*u2)*((e*u0^2)⁻¹*e^1*u53))*(1^8))*((e*e^0*u42)^2)))-((((16*u2)*((e*u0^2)⁻¹*e^2*u54))*(1^8))*(e*e^0*u42))) := by

  have hm : (u0^(-6:ℤ)*(e*u0⁻¹^2)^2)*u0^10=e^2 := by
    rw [zpow_neg,show u0^(6:ℤ)=u0^6 from zpow_natCast _ 6,mul_pow,inv_pow,inv_pow,
      mul_left_comm,←mul_inv_rev,mul_assoc,show (u0^2)^2*u0^6=u0^10 by ring,
      inv_mul_cancel₀ (pow_ne_zero _ nk),mul_one]
  have hg := mul_inv_cancel₀ (mul_ne_zero ne (pow_ne_zero 2 nk))
  apply mul_right_cancel₀ (pow_ne_zero 10 nk)
  rw [mul_right_comm _ _ (u0^10),hm]
  linear_combination -(e^2*(0+i*(((((((((-32)*u2)*u43)*u53)*(u0^8))+(((((32*u2)*u43)*(u0^8))*u52)*u42))-((((16*u2)*u44)*(u0^8))*u52))+((((32*u2)*u53)*(u0^8))*(u42^2)))-((((16*u2)*u54)*(u0^8))*u42))))*hg

noncomputable def coreR2 {F : Type} [Field F] (a b p r ν ι C : F) := -4*a*ν*(8*ι*C*ν+1)

theorem readR2 (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (van : (2:ℕ)=2 → ShearGd.Z h i∈O)
    {v : ResidueField O} (hv : Reduces O (Vt h i/(e*k h^2)) v) :
    coreR2 (putConstant f.co (m.a:ℂ)) (putConstant f.co (m.b:ℂ)) (putConstant f.co (r.p₂ 0:ℂ)) (putConstant f.co (r.p₂ 2:ℂ)) (ν:ResidueField O) ι v = 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have xt := f.readScale 2 (by decide) hv
  have hr := topR2 r rows f van (as_member hv)
  rw [rowR2_unfold,rowR2_resize e i (k h) (realInclusion m.a) (X h) (δ (X h)) (δ (δ (X h))) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i))) f.ne nk] at hr
  have xx := simple f.toPlace (xmem h) f.hx
  have h0 := Reduces.one O
  have h2 := f.co.specialize (m.a:ℂ)
  have h42 := (go xx f.toPlace 0).value
  have h43 := (go xx f.toPlace 1).value
  have h44 := (go xx f.toPlace 2).value
  have h52 := (go xt f.toPlace 0).value
  have h53 := (go xt f.toPlace 1).value
  have h54 := (go xt f.toPlace 2).value
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using f.co.specialize (4:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using f.co.specialize (16:ℂ)
  have n32 : Reduces O 32 32 := by simpa only [map_ofNat] using f.co.specialize (32:ℂ)
  have v0 := (((n4.mul h2).mul h43).mul (h0.pow 10)).add (f.ri.mul (((((((((n32.neg).mul h2).mul h43).mul h53).mul (h0.pow 8)).add (((((n32.mul h2).mul h43).mul (h0.pow 8)).mul h52).mul h42)).sub ((((n16.mul h2).mul h44).mul (h0.pow 8)).mul h52)).add ((((n32.mul h2).mul h53).mul (h0.pow 8)).mul (h42.pow 2))).sub ((((n16.mul h2).mul h54).mul (h0.pow 8)).mul h42)))
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,r1,r2,r3,r4,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  unfold coreR2
  linear_combination hit


end QSR.Integration.Ord.AxisField.Lower.Small0af
