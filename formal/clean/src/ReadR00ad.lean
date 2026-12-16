import CutR00ad
import Rates0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGd Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

theorem rowR0_unfold (h : Ready u m) (r : Remaining) (i : K) :
    rowR0 h r i=(((((2*(realInclusion m.a))*((k h)^8))*((realInclusion m.lam)^2))*((ShearGd.Z h i)^2))-(((((2*(realInclusion m.a))*((k h)^8))*((realInclusion m.lam)^2))*(ShearGd.Z h i))*(X h)))+i*((((((((((((((((((-32)*(realInclusion m.a))*(δ (X h)))*(δ (Vt h i)))*((k h)^8))-(((((40*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(ShearGd.Z h i)))+(((((32*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(X h)))-((((16*(realInclusion m.a))*(δ (δ (X h))))*((k h)^8))*(Vt h i)))+((((8*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((ShearGd.Z h i)^2)))-(((((72*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*(ShearGd.Z h i))*(X h)))+((((32*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((X h)^2)))+((((16*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(ShearGd.Z h i)))-((((16*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(X h)))-((((12*(realInclusion m.a))*((k h)^8))*(realInclusion (r.p₂ 1)))*((ShearGd.Z h i)^2)))+(((((12*(realInclusion m.a))*((k h)^8))*(realInclusion (r.p₂ 1)))*(ShearGd.Z h i))*(X h)))-((((24*(realInclusion m.a))*((k h)^8))*(Vt h i))*((ShearGd.Z h i)^3)))+(((((64*(realInclusion m.a))*((k h)^8))*(Vt h i))*((ShearGd.Z h i)^2))*(X h)))-(((((16*(realInclusion m.a))*((k h)^8))*(Vt h i))*(ShearGd.Z h i))*((X h)^2))) := by
  have z : rowR0 h r i = (((((((2:ℕ):K)*(realInclusion m.a))*((k h)^8))*((realInclusion m.lam)^2))*((ShearGd.Z h i)^2))-(((((((2:ℕ):K)*(realInclusion m.a))*((k h)^8))*((realInclusion m.lam)^2))*(ShearGd.Z h i))*(X h)))+i*((((((((((((((((((-((32:ℕ):K))*(realInclusion m.a))*(δ (X h)))*(δ (Vt h i)))*((k h)^8))-(((((((40:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(ShearGd.Z h i)))+(((((((32:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(X h)))-((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (X h))))*((k h)^8))*(Vt h i)))+((((((8:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((ShearGd.Z h i)^2)))-(((((((72:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*(ShearGd.Z h i))*(X h)))+((((((32:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((X h)^2)))+((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(ShearGd.Z h i)))-((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(X h)))-((((((12:ℕ):K)*(realInclusion m.a))*((k h)^8))*(realInclusion (r.p₂ 1)))*((ShearGd.Z h i)^2)))+(((((((12:ℕ):K)*(realInclusion m.a))*((k h)^8))*(realInclusion (r.p₂ 1)))*(ShearGd.Z h i))*(X h)))-((((((24:ℕ):K)*(realInclusion m.a))*((k h)^8))*(Vt h i))*((ShearGd.Z h i)^3)))+(((((((64:ℕ):K)*(realInclusion m.a))*((k h)^8))*(Vt h i))*((ShearGd.Z h i)^2))*(X h)))-(((((((16:ℕ):K)*(realInclusion m.a))*((k h)^8))*(Vt h i))*(ShearGd.Z h i))*((X h)^2))) := rfl
  simpa only [Nat.cast_zero,Nat.cast_ofNat] using z

theorem rowR0_resize {F : Type} [Field F] (e i u0 u2 u4 u7 u41 u42 u43 u44 u52 u53 u54 : F) (ne : e≠0) (nk : u0≠0) :
    u0^(-4:ℤ)*(e*u0⁻¹^2)^2*((((((2*u2)*(u0^8))*(u4^2))*(u41^2))-(((((2*u2)*(u0^8))*(u4^2))*u41)*u42))+i*((((((((((((((((((-32)*u2)*u43)*u53)*(u0^8))-(((((40*u2)*u43)*(u0^8))*u52)*u41))+(((((32*u2)*u43)*(u0^8))*u52)*u42))-((((16*u2)*u44)*(u0^8))*u52))+((((8*u2)*u53)*(u0^8))*(u41^2)))-(((((72*u2)*u53)*(u0^8))*u41)*u42))+((((32*u2)*u53)*(u0^8))*(u42^2)))+((((16*u2)*u54)*(u0^8))*u41))-((((16*u2)*u54)*(u0^8))*u42))-((((12*u2)*(u0^8))*u7)*(u41^2)))+(((((12*u2)*(u0^8))*u7)*u41)*u42))-((((24*u2)*(u0^8))*u52)*(u41^3)))+(((((64*u2)*(u0^8))*u52)*(u41^2))*u42))-(((((16*u2)*(u0^8))*u52)*u41)*(u42^2))))=(((((2*u2)*(1^8))*(u4^2))*((e*u41)^2))-(((((2*u2)*(1^8))*(u4^2))*(e*u41))*(e*e^0*u42)))+i*((((((((((((((((((-32)*u2)*(e*e^1*u43))*((e*u0^0)⁻¹*e^1*u53))*(1^8))-(((((40*u2)*(e*e^1*u43))*(1^8))*((e*u0^0)⁻¹*e^0*u52))*(e*u41)))+(((((32*u2)*(e*e^1*u43))*(1^8))*((e*u0^0)⁻¹*e^0*u52))*(e*e^0*u42)))-((((16*u2)*(e*e^2*u44))*(1^8))*((e*u0^0)⁻¹*e^0*u52)))+((((8*u2)*((e*u0^0)⁻¹*e^1*u53))*(1^8))*((e*u41)^2)))-(((((72*u2)*((e*u0^0)⁻¹*e^1*u53))*(1^8))*(e*u41))*(e*e^0*u42)))+((((32*u2)*((e*u0^0)⁻¹*e^1*u53))*(1^8))*((e*e^0*u42)^2)))+((((16*u2)*((e*u0^0)⁻¹*e^2*u54))*(1^8))*(e*u41)))-((((16*u2)*((e*u0^0)⁻¹*e^2*u54))*(1^8))*(e*e^0*u42)))-((((12*u2)*(1^8))*u7)*((e*u41)^2)))+(((((12*u2)*(1^8))*u7)*(e*u41))*(e*e^0*u42)))-((((24*u2)*(1^8))*((e*u0^0)⁻¹*e^0*u52))*((e*u41)^3)))+(((((64*u2)*(1^8))*((e*u0^0)⁻¹*e^0*u52))*((e*u41)^2))*(e*e^0*u42)))-(((((16*u2)*(1^8))*((e*u0^0)⁻¹*e^0*u52))*(e*u41))*((e*e^0*u42)^2))) := by
  rw [zpow_neg,show u0^(4:ℤ)=u0^4 from zpow_natCast _ 4]
  field_simp [ne,nk]
  ring

noncomputable def coreR0 {F : Type} [Field F] (a l q ν ι C : F) := 2*a*(ν-1)*(ι*(8*C*(ν-1)+6*q)-l^2)

theorem readR0 (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (van : (0:ℕ)≠0 → m.lam=0 ∧ r.p₂ 1=0)
    {v : ResidueField O} (hv : Reduces O (Vt h i/(e*k h^0)) v) :
    coreR0 (putConstant f.co (m.a:ℂ)) (putConstant f.co (m.lam:ℂ)) (putConstant f.co (r.p₂ 1:ℂ)) (ν:ResidueField O) ι v = 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have xt := f.readScale 0 (by decide) hv
  have hr := topR0 r rows f van (as_member hv)
  rw [rowR0_unfold,rowR0_resize e i (k h) (realInclusion m.a) (realInclusion m.lam) (realInclusion (r.p₂ 1)) (ShearGd.Z h i) (X h) (δ (X h)) (δ (δ (X h))) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i))) f.ne nk] at hr
  have xx := simple f.toPlace (xmem h) f.hx
  have h0 := Reduces.one O
  have h2 := f.co.specialize (m.a:ℂ)
  have h4 := f.co.specialize (m.lam:ℂ)
  have h7 := f.co.specialize (r.p₂ 1:ℂ)
  have h41 := f.zz
  have h42 := (xx.run f.toPlace 0).value
  have h43 := (xx.run f.toPlace 1).value
  have h44 := (xx.run f.toPlace 2).value
  have h52 := (xt.run f.toPlace 0).value
  have h53 := (xt.run f.toPlace 1).value
  have h54 := (xt.run f.toPlace 2).value
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using f.co.specialize (2:ℂ)
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using f.co.specialize (8:ℂ)
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using f.co.specialize (12:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using f.co.specialize (16:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using f.co.specialize (24:ℂ)
  have n32 : Reduces O 32 32 := by simpa only [map_ofNat] using f.co.specialize (32:ℂ)
  have n40 : Reduces O 40 40 := by simpa only [map_ofNat] using f.co.specialize (40:ℂ)
  have n64 : Reduces O 64 64 := by simpa only [map_ofNat] using f.co.specialize (64:ℂ)
  have n72 : Reduces O 72 72 := by simpa only [map_ofNat] using f.co.specialize (72:ℂ)
  have v0 := (((((n2.mul h2).mul (h0.pow 8)).mul (h4.pow 2)).mul (h41.pow 2)).sub (((((n2.mul h2).mul (h0.pow 8)).mul (h4.pow 2)).mul h41).mul h42)).add (f.ri.mul ((((((((((((((((((n32.neg).mul h2).mul h43).mul h53).mul (h0.pow 8)).sub (((((n40.mul h2).mul h43).mul (h0.pow 8)).mul h52).mul h41)).add (((((n32.mul h2).mul h43).mul (h0.pow 8)).mul h52).mul h42)).sub ((((n16.mul h2).mul h44).mul (h0.pow 8)).mul h52)).add ((((n8.mul h2).mul h53).mul (h0.pow 8)).mul (h41.pow 2))).sub (((((n72.mul h2).mul h53).mul (h0.pow 8)).mul h41).mul h42)).add ((((n32.mul h2).mul h53).mul (h0.pow 8)).mul (h42.pow 2))).add ((((n16.mul h2).mul h54).mul (h0.pow 8)).mul h41)).sub ((((n16.mul h2).mul h54).mul (h0.pow 8)).mul h42)).sub ((((n12.mul h2).mul (h0.pow 8)).mul h7).mul (h41.pow 2))).add (((((n12.mul h2).mul (h0.pow 8)).mul h7).mul h41).mul h42)).sub ((((n24.mul h2).mul (h0.pow 8)).mul h52).mul (h41.pow 3))).add (((((n64.mul h2).mul (h0.pow 8)).mul h52).mul (h41.pow 2)).mul h42)).sub (((((n16.mul h2).mul (h0.pow 8)).mul h52).mul h41).mul (h42.pow 2))))
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,r1,r2,r3,r4,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  unfold coreR0
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
