import CutH20af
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
theorem rowH2_unfold (h : Ready u m) (r : Remaining) (i : K) :
    rowH2 h r i=(((((((((((96*((realInclusion m.a)^2))*((δ (X h))^2))*((k h)^10))*(Vt h i))-(((((96*((realInclusion m.a)^2))*(δ (X h)))*(δ (Vt h i)))*((k h)^10))*(X h)))-((((48*((realInclusion m.a)^2))*(δ (X h)))*(δ (δ (Vt h i))))*((k h)^10)))+((((48*((realInclusion m.a)^2))*(δ (δ (X h))))*(δ (Vt h i)))*((k h)^10)))+(((((96*((realInclusion m.a)^2))*(δ (δ (X h))))*((k h)^10))*(Vt h i))*(X h)))+((((48*((realInclusion m.a)^2))*(δ (δ (δ (X h)))))*((k h)^10))*(Vt h i)))-((((96*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^10))*((X h)^2)))-((((48*((realInclusion m.a)^2))*((k h)^10))*(δ (δ (δ (Vt h i)))))*(X h)))+i*(((((((-72)*((realInclusion m.a)^2))*(δ (X h)))*((k h)^12))*(X h))+(((12*((realInclusion m.a)^2))*(δ (δ (X h))))*((k h)^12)))-(((96*((realInclusion m.a)^2))*((k h)^12))*((X h)^3))) := by
  have z : rowH2 h r i = (((((((((((((96:ℕ):K)*((realInclusion m.a)^2))*((δ (X h))^2))*((k h)^10))*(Vt h i))-(((((((96:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*(δ (Vt h i)))*((k h)^10))*(X h)))-((((((48:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*(δ (δ (Vt h i))))*((k h)^10)))+((((((48:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (X h))))*(δ (Vt h i)))*((k h)^10)))+(((((((96:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (X h))))*((k h)^10))*(Vt h i))*(X h)))+((((((48:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (δ (X h)))))*((k h)^10))*(Vt h i)))-((((((96:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^10))*((X h)^2)))-((((((48:ℕ):K)*((realInclusion m.a)^2))*((k h)^10))*(δ (δ (δ (Vt h i)))))*(X h)))+i*(((((((-((72:ℕ):K))*((realInclusion m.a)^2))*(δ (X h)))*((k h)^12))*(X h))+(((((12:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (X h))))*((k h)^12)))-(((((96:ℕ):K)*((realInclusion m.a)^2))*((k h)^12))*((X h)^3))) := rfl
  simpa only [Nat.cast_zero,Nat.cast_ofNat] using z

theorem rowH2_resize {F : Type} [Field F] (e i u0 u2 u42 u43 u44 u45 u52 u53 u54 u55 : F) (ne : e≠0) (nk : u0≠0) :
    u0^(-6:ℤ)*(e*u0⁻¹^2)^3*((((((((((((96*(u2^2))*(u43^2))*(u0^10))*u52)-(((((96*(u2^2))*u43)*u53)*(u0^10))*u42))-((((48*(u2^2))*u43)*u54)*(u0^10)))+((((48*(u2^2))*u44)*u53)*(u0^10)))+(((((96*(u2^2))*u44)*(u0^10))*u52)*u42))+((((48*(u2^2))*u45)*(u0^10))*u52))-((((96*(u2^2))*u54)*(u0^10))*(u42^2)))-((((48*(u2^2))*(u0^10))*u55)*u42))+i*(((((((-72)*(u2^2))*u43)*(u0^12))*u42)+(((12*(u2^2))*u44)*(u0^12)))-(((96*(u2^2))*(u0^12))*(u42^3))))=(((((((((((96*(u2^2))*((e*e^1*u43)^2))*(1^10))*((e*u0^2)⁻¹*e^0*u52))-(((((96*(u2^2))*(e*e^1*u43))*((e*u0^2)⁻¹*e^1*u53))*(1^10))*(e*e^0*u42)))-((((48*(u2^2))*(e*e^1*u43))*((e*u0^2)⁻¹*e^2*u54))*(1^10)))+((((48*(u2^2))*(e*e^2*u44))*((e*u0^2)⁻¹*e^1*u53))*(1^10)))+(((((96*(u2^2))*(e*e^2*u44))*(1^10))*((e*u0^2)⁻¹*e^0*u52))*(e*e^0*u42)))+((((48*(u2^2))*(e*e^3*u45))*(1^10))*((e*u0^2)⁻¹*e^0*u52)))-((((96*(u2^2))*((e*u0^2)⁻¹*e^2*u54))*(1^10))*((e*e^0*u42)^2)))-((((48*(u2^2))*(1^10))*((e*u0^2)⁻¹*e^3*u55))*(e*e^0*u42)))+i*(((((((-72)*(u2^2))*(e*e^1*u43))*(1^12))*(e*e^0*u42))+(((12*(u2^2))*(e*e^2*u44))*(1^12)))-(((96*(u2^2))*(1^12))*((e*e^0*u42)^3))) := by

  have hm : (u0^(-6:ℤ)*(e*u0⁻¹^2)^3)*u0^12=e^3 := by
    rw [zpow_neg,show u0^(6:ℤ)=u0^6 from zpow_natCast _ 6,mul_pow,inv_pow,inv_pow,
      mul_left_comm,←mul_inv_rev,mul_assoc,show (u0^2)^3*u0^6=u0^12 by ring,
      inv_mul_cancel₀ (pow_ne_zero _ nk),mul_one]
  have hg := mul_inv_cancel₀ (mul_ne_zero ne (pow_ne_zero 2 nk))
  apply mul_right_cancel₀ (pow_ne_zero 12 nk)
  rw [mul_right_comm _ _ (u0^12),hm]
  linear_combination -(e^3*((((((((((((96*(u2^2))*(u43^2))*(u0^10))*u52)-(((((96*(u2^2))*u43)*u53)*(u0^10))*u42))-((((48*(u2^2))*u43)*u54)*(u0^10)))+((((48*(u2^2))*u44)*u53)*(u0^10)))+(((((96*(u2^2))*u44)*(u0^10))*u52)*u42))+((((48*(u2^2))*u45)*(u0^10))*u52))-((((96*(u2^2))*u54)*(u0^10))*(u42^2)))-((((48*(u2^2))*(u0^10))*u55)*u42))+i*0))*hg

noncomputable def coreH2 {F : Type} [Field F] (a b p r ν ι C : F) := -24*a^2*ν*(ν-1)*(32*C*ν^2+24*C*ν-8*C-4*ι*ν-ι)

theorem readH2 (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (van : (2:ℕ)=2 → ShearGd.Z h i∈O)
    {v : ResidueField O} (hv : Reduces O (Vt h i/(e*k h^2)) v) :
    coreH2 (putConstant f.co (m.a:ℂ)) (putConstant f.co (m.b:ℂ)) (putConstant f.co (r.p₂ 0:ℂ)) (putConstant f.co (r.p₂ 2:ℂ)) (ν:ResidueField O) ι v = 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have xt := f.readScale 2 (by decide) hv
  have hr := topH2 r rows f van (as_member hv)
  rw [rowH2_unfold,rowH2_resize e i (k h) (realInclusion m.a) (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h)))) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i))) (δ (δ (δ (Vt h i)))) f.ne nk] at hr
  have xx := simple f.toPlace (xmem h) f.hx
  have h0 := Reduces.one O
  have h2 := f.co.specialize (m.a:ℂ)
  have h42 := (go xx f.toPlace 0).value
  have h43 := (go xx f.toPlace 1).value
  have h44 := (go xx f.toPlace 2).value
  have h45 := (go xx f.toPlace 3).value
  have h52 := (go xt f.toPlace 0).value
  have h53 := (go xt f.toPlace 1).value
  have h54 := (go xt f.toPlace 2).value
  have h55 := (go xt f.toPlace 3).value
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using f.co.specialize (12:ℂ)
  have n48 : Reduces O 48 48 := by simpa only [map_ofNat] using f.co.specialize (48:ℂ)
  have n72 : Reduces O 72 72 := by simpa only [map_ofNat] using f.co.specialize (72:ℂ)
  have n96 : Reduces O 96 96 := by simpa only [map_ofNat] using f.co.specialize (96:ℂ)
  have v0 := (((((((((((n96.mul (h2.pow 2)).mul (h43.pow 2)).mul (h0.pow 10)).mul h52).sub (((((n96.mul (h2.pow 2)).mul h43).mul h53).mul (h0.pow 10)).mul h42)).sub ((((n48.mul (h2.pow 2)).mul h43).mul h54).mul (h0.pow 10))).add ((((n48.mul (h2.pow 2)).mul h44).mul h53).mul (h0.pow 10))).add (((((n96.mul (h2.pow 2)).mul h44).mul (h0.pow 10)).mul h52).mul h42)).add ((((n48.mul (h2.pow 2)).mul h45).mul (h0.pow 10)).mul h52)).sub ((((n96.mul (h2.pow 2)).mul h54).mul (h0.pow 10)).mul (h42.pow 2))).sub ((((n48.mul (h2.pow 2)).mul (h0.pow 10)).mul h55).mul h42)).add (f.ri.mul (((((((n72.neg).mul (h2.pow 2)).mul h43).mul (h0.pow 12)).mul h42).add (((n12.mul (h2.pow 2)).mul h44).mul (h0.pow 12))).sub (((n96.mul (h2.pow 2)).mul (h0.pow 12)).mul (h42.pow 3))))
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,r1,r2,r3,r4,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  unfold coreH2
  linear_combination hit


end QSR.Integration.Ord.AxisField.Lower.Small0af
