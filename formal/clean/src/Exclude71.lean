import Quartic71
import Lift71
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem incompatible71 {F : Type} [Field F] [CharZero F] {x d f : F}
    (nx : x ≠ 0) (quart : 4*(d/x^2)^4-(d/x^2)^3+22*(d/x^2)-8=0)
    (row : x*f+d^2-2*x^2*d=0) (rate : x*f-2*d^2=0) : False := by
  have p : d*(3*d-2*x^2)=0 := by linear_combination row-rate
  rcases mul_eq_zero.mp p with z|z
  · rw [z] at quart
    norm_num at quart
  have r : d / x^2 = 2/3 := by
    apply (div_eq_iff (pow_ne_zero _ nx)).mpr
    linear_combination z/3
  rw [r] at quart
  norm_num at quart

theorem not_fast71 (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w v : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (sr : Reduces O (η / (k h)⁻¹^2) 0) : Reduces O (η * X h) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ne : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have eq := (mul_div_cancel₀ η ne).symm
  have datum (z : K) (m : z ∈ O) : ∃ a, Reduces O z a := ⟨_,Reduces.self (⟨z,m⟩ : O)⟩
  obtain ⟨my,md,me,mf⟩ := xy70 h g
  obtain ⟨x,hx⟩ := datum _ g.x
  obtain ⟨y,hy⟩ := datum _ my
  obtain ⟨d,hd⟩ := datum _ md
  obtain ⟨e,he⟩ := datum _ me
  obtain ⟨f,hf⟩ := datum _ mf
  by_cases nx : x = 0
  · exact nx ▸ hx
  exfalso
  have quart := quartic71 h r co st g (as_member hw) (as_member hu) sr eq rows hx hd nx
  have o : Reduces O ((k h)⁻¹^2 / (k h)⁻¹^2) 1 := by rw [div_self ne];exact Reduces.one O
  have rr := transfer70 h r co st g hw hu hx hy hd he hf rows ne o sr
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_mul,zero_add,one_pow,one_mul] at rr
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have row := (mul_eq_zero.mp rr).resolve_left (pow_ne_zero _ na)
  have mx : X h ∈ intrinsic h :=
    (show L h 1 ≤ intrinsic h from layer_le δ _ _ (fun i _ => seeds δ _ _ i))
      (first_coords h).2.2.2
  have xn : X h ≠ 0 := right_ne_zero_of_mul (hx.nonzero nx)
  have zp := hd.div (hx.pow 2) (pow_ne_zero _ nx)
  rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ g.ne)] at zp
  have drift := const71 h co g (div_mem (intrinsic_stable h _ mx) (pow_mem mx 2)) zp quart
  rw [derive71 xn] at drift
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have rate := (((hx.mul hf).sub (two.mul (hd.pow 2))).div (hx.pow 3)
    (pow_ne_zero _ nx)).unique drift
  exact incompatible71 nx quart row ((div_eq_zero_iff.mp rate).resolve_right (pow_ne_zero _ nx))

end QSR.Integration.Ord.AxisField.Lower
