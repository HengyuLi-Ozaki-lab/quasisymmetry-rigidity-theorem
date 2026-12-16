import SubHGc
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

theorem subH_scale {F : Type} [Field F] (e s t χ τ u41 u52 u53 u54 u55 : F)
    (ns : s≠0) (nt : t≠0) (eq : e=s*t)
    (ex : χ=s) (et : τ=s) :
    s^5*t^4*(((((24*u53)*(u41^3))-((22*u54)*(u41^2)))+((4*u55)*u41))+((56*u52)*(u41^4)))=(((((24*(τ*e^1*u53))*((e*u41)^3))-((22*(τ*e^2*u54))*((e*u41)^2)))+((4*(τ*e^3*u55))*(e*u41)))+((56*(τ*e^0*u52))*((e*u41)^4))) := by
  rw [eq,et]
  ring

theorem subH_value (r : Remaining) (rows : FieldRows h r)
    (g : Chart h O e κ) (f : Frame O s t (1,1) (0,0) (symbolW0q h r))
    (eq : e=s*t) {v y : ResidueField O}
    (xt : ReadAt h O e (s) (torque h) v y)
    : -2*y*(2*v+7)*(v^2+5*v-4)=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have u := subH_face r rows f
  rw [subH_read,subH_scale e s t (s) (s) (W h) (δ^[0] (torque h)) (δ^[1] (torque h)) (δ^[2] (torque h)) (δ^[3] (torque h)) f.ns f.nt eq rfl rfl] at u
  have h41 := g.hw
  have h52 := (xt.run g 0).value
  have h53 := (xt.run g 1).value
  have h54 := (xt.run g 2).value
  have h55 := (xt.run g 3).value
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using g.co.specialize (4:ℂ)
  have n22 : Reduces O 22 22 := by simpa only [map_ofNat] using g.co.specialize (22:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using g.co.specialize (24:ℂ)
  have n56 : Reduces O 56 56 := by simpa only [map_ofNat] using g.co.specialize (56:ℂ)
  have v0 := (((((n24.mul h53).mul (h41.pow 3)).sub ((n22.mul h54).mul (h41.pow 2))).add ((n4.mul h55).mul h41)).add ((n56.mul h52).mul (h41.pow 4)))
  have hit := v0.unique u
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,show ∀ d : ResidueField O, rf d 5 = (d+(4:ℕ))*rf d 4 from fun _ => rfl,show ∀ d : ResidueField O, rf d 6 = (d+(5:ℕ))*rf d 5 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.ShearGc
