import Rates75
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem null75 (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w v b : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nv : v ≠ 0) (hb : Reduces O (η / (k h)⁻¹^2) b) (nb : b ≠ 0)
    (all : Still75 h O η) (p : η * X h = 1) (du : Reduces O (η * δ (U h)) 0) :
    Reduces O (δ η) (-2) ∧ b^2*v^2+(putConstant co (m.a:ℂ))^2=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have d := scale75 h co g all p hb nb
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mu := l (first_coords h).2.2.1
  have my : y68 h ∈ intrinsic h :=
    add_mem (div_mem (intrinsic_stable h _ mu) mu) (mul_mem (natCast_mem (intrinsic h) 2) mx)
  have hx : Reduces O (η*X h) 1 := by rw [p];exact Reduces.one O
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have hy : Reduces O (η*y68 h) 2 := by
    rw [y68,mul_add,← mul_div_assoc,mul_left_comm η 2,div_eq_mul_inv]
    simpa only [zero_mul,zero_add,mul_one] using (du.mul (hu.inv nv)).add (two.mul hx)
  have dx : Reduces O (η^2*δ (X h)) 2 := by
    simpa only [Nat.cast_one,mul_one] using rate75 h g all d mx 1 (by simpa only [pow_one] using hx :
      Reduces O (η^1*X h) 1)
  have dy : Reduces O (η^2*δ (y68 h)) 4 := by
    have a := rate75 h g all d my 1 (by simpa only [pow_one] using hy : Reduces O (η^1*y68 h) 2)
    norm_num at a
    exact a
  have dd : Reduces O (η^3*δ (δ (X h))) 8 := by
    have a := rate75 h g all d (intrinsic_stable h _ mx) 2 dx
    norm_num at a
    exact a
  have nt : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have a : Reduces O ((k h)⁻¹^2 / (k h)⁻¹^2) 1 := by rw [div_self nt];exact Reduces.one O
  have e := transfer70 h r co st g hw hu hx hy dx dy dd rows nt a hb
  refine ⟨d,?_⟩
  linear_combination e / 8

end QSR.Integration.Ord.AxisField.Lower
