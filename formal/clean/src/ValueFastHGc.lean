import FastHGc
import PhysGc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGb
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e s t : K} {κ : ResidueField O}

theorem fastH_scale {F : Type} [Field F] (e s t χ τ u41 u42 u52 u53 u54 : F)
    (ns : s≠0) (nt : t≠0) (eq : e=s*t)
    (ex : χ=s*t) (et : τ=s*t^2) :
    s^5*t^8*((((((((-8)*(u53^2))*u52)+(((6*u53)*(u52^2))*u41))+(((16*u53)*(u52^2))*u42))-((8*u54)*(u52^2)))-((6*(u52^3))*(u41^2)))-(((4*(u52^3))*u41)*u42))=((((((((-8)*((τ*e^1*u53)^2))*(τ*e^0*u52))+(((6*(τ*e^1*u53))*((τ*e^0*u52)^2))*(e*u41)))+(((16*(τ*e^1*u53))*((τ*e^0*u52)^2))*(χ*e^0*u42)))-((8*(τ*e^2*u54))*((τ*e^0*u52)^2)))-((6*((τ*e^0*u52)^3))*((e*u41)^2)))-(((4*((τ*e^0*u52)^3))*(e*u41))*(χ*e^0*u42))) := by
  rw [eq,ex,et]
  ring

theorem fastH_value (r : Remaining) (rows : FieldRows h r)
    (g : Chart h O e κ) (f : Frame O s t (1,1) (1,2) (symbolW0q h r))
    (eq : e=s*t) {v : ResidueField O}
    (xx : ReadAt h O e (s*t) (X h) 1 0)
    (xt : ReadAt h O e (s*t^2) (torque h) v 1)
    : -2*(8*v^2+7*v+3)=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have u := fastH_face r rows f
  rw [fastH_read,fastH_scale e s t (s*t) (s*t^2) (W h) (δ^[0] (X h)) (δ^[0] (torque h)) (δ^[1] (torque h)) (δ^[2] (torque h)) f.ns f.nt eq rfl rfl] at u
  have h41 := g.hw
  have h42 := (xx.run g 0).value
  have h52 := (xt.run g 0).value
  have h53 := (xt.run g 1).value
  have h54 := (xt.run g 2).value
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using g.co.specialize (4:ℂ)
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using g.co.specialize (6:ℂ)
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using g.co.specialize (8:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using g.co.specialize (16:ℂ)
  have v0 := ((((((((n8.neg).mul (h53.pow 2)).mul h52).add (((n6.mul h53).mul (h52.pow 2)).mul h41)).add (((n16.mul h53).mul (h52.pow 2)).mul h42)).sub ((n8.mul h54).mul (h52.pow 2))).sub ((n6.mul (h52.pow 3)).mul (h41.pow 2))).sub (((n4.mul (h52.pow 3)).mul h41).mul h42))
  have hit := v0.unique u
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,show ∀ d : ResidueField O, rf d 5 = (d+(4:ℕ))*rf d 4 from fun _ => rfl,show ∀ d : ResidueField O, rf d 6 = (d+(5:ℕ))*rf d 5 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.ShearGc
