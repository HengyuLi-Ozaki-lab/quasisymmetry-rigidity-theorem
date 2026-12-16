import Consequence71
import Edge70
import CheckG71
import CheckCombo71
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    {ρ : K} (sr : Reduces O ρ 0) (eq : η = (k h)⁻¹^2 * ρ)

noncomputable def top71 {F : Type} [Field F] (x y : F) :=
  (- (25*x^8) + 3*x^6*y) + ((27*x^4*y^2 - 17*x^2*y^3) + 4*y^4)

theorem top_value71 {k a x y η ρ : K} (eq : η = k⁻¹^2 * ρ) :
    k⁻¹^16 * ρ^9 * ((4096*(k^2)⁻¹ * (a^4)⁻¹ * x) * top71 x y) =
      4096 * (a^4)⁻¹ * (η*x) * top71 (η*x) (η^2*y) := by
  rw [eq,← inv_pow]
  unfold top71
  ring

include co st g hw hu sr eq in
theorem quartic71 (rows : FieldRows h r) {x d : ResidueField O}
    (hx : Reduces O (η*X h) x) (hd : Reduces O (η^2*δ (X h)) d) (nx : x ≠ 0) :
    4*(d/x^2)^4 - (d/x^2)^3 + 22*(d/x^2) - 8 = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have z := consequence71 h r co st g hw hu sr eq rows lowG71 identity71
  let i := (k h)⁻¹ * δ^[1] (k h)
  let j := (k h)⁻¹ * δ^[2] (k h)
  let a := realInclusion m.a
  change Reduces O ((k h)⁻¹^16 * ρ^9 * ((4096*((k h)^2)⁻¹ * (a^4)⁻¹ * i) * top71 i j)) 0 at z
  rw [top_value71 eq] at z
  obtain ⟨_,_,_,b⟩ := xy70 h g
  have f := Reduces.self (⟨_,b⟩ : O)
  obtain ⟨rx,ry,_⟩ := k70 h co hx hd f
  let y := x^2+d
  have r3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have r4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have r17 : Reduces O 17 17 := by simpa only [map_ofNat] using co.specialize (17:ℂ)
  have r25 : Reduces O 25 25 := by simpa only [map_ofNat] using co.specialize (25:ℂ)
  have r27 : Reduces O 27 27 := by simpa only [map_ofNat] using co.specialize (27:ℂ)
  have r4096 : Reduces O 4096 4096 := by simpa only [map_ofNat] using co.specialize (4096:ℂ)
  have ra : Reduces O a _ := co.specialize (m.a:ℂ)
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have rr : Reduces O (top71 (η*i) (η^2*j)) (top71 x y) :=
    (((r25.mul (rx.pow 8)).neg).add ((r3.mul (rx.pow 6)).mul ry)).add
      ((((r27.mul (rx.pow 4)).mul (ry.pow 2)).sub
        ((r17.mul (rx.pow 2)).mul (ry.pow 3))).add (r4.mul (ry.pow 4)))
  have v := (((r4096.mul ((ra.pow 4).inv (pow_ne_zero _ na))).mul rx).mul rr).unique z
  have zero := (mul_eq_zero.mp v).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 4 na))) nx)
  dsimp only [y,top71] at zero
  field_simp
  linear_combination x^8 * zero

end QSR.Integration.Ord.AxisField.Lower
