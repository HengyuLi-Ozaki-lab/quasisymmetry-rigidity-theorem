import Assembly93
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}


noncomputable def disc94 := read55 h r (dot81 r81 r81)

/-- The two exact position coordinates have limiting square sum zero
on the null branch. All representatives are in the same intrinsic field. -/
theorem disc_small94 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    {w b s : ResidueField O} (hw : Reduces O (W h) w)
    (hb : Reduces O ((X h)⁻¹ / (k h)⁻¹^2) b) (nb : b ≠ 0)
    (hs : Reduces O (S74 h) s) (null : (2*putConstant co (m.a:ℂ)/b)^2+s^2=0) :
    disc94 h r ∈ intrinsic h ∧ Reduces O ((k h)⁻¹^4 * disc94 h r) 0 := by
  let a := realInclusion m.a
  let U := 2*a*(X h-W h)
  let V := (k h)^2*S74 h-a^2*((k h)^2)⁻¹
  have disc : disc94 h r = U^2+V^2 := by
    obtain ⟨s₁,x₁,w₁,_⟩ := readS74 h r
    rw [pow_two U,pow_two V]
    unfold U V
    rw [← s₁,← x₁,← w₁]
    rfl
  rw [disc]
  constructor
  · have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    have ma : a ∈ intrinsic h := (intrinsic h).algebraMap_mem (m.a:ℂ)
    have mk : (k h)^2 ∈ intrinsic h := pow_mem (intrinsic_jets h 0).1 2
    have mu : U ∈ intrinsic h := mul_mem (mul_mem (natCast_mem _ 2) ma)
      (sub_mem (l (first_coords h).2.2.2) (l (first_coords h).2.1))
    have mv : V ∈ intrinsic h := sub_mem (mul_mem mk (mem74 h).1)
      (mul_mem (pow_mem ma 2) (inv_mem mk))
    exact add_mem (pow_mem mu 2) (pow_mem mv 2)
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize (m.a:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ru : Reduces O ((k h)⁻¹^2*U) (2*putConstant co (m.a:ℂ)/b) := by
    have lead := hb.inv nb
    rw [inv_div,div_inv_eq_mul] at lead
    have small := (st.pow 2).mul hw
    rw [show (0:ResidueField O)^2=0 by norm_num,zero_mul] at small
    have q := (two.mul ra).mul (lead.sub small)
    rw [sub_zero,← div_eq_mul_inv] at q
    convert q using 1
    unfold U
    ring
  have rv : Reduces O ((k h)⁻¹^2*V) s := by
    have small := (ra.pow 2).mul (st.pow 4)
    rw [show (0:ResidueField O)^4=0 by norm_num,mul_zero] at small
    have q := hs.sub small
    rw [sub_zero] at q
    convert q using 1
    unfold V
    rw [mul_sub,← mul_assoc,← mul_pow,inv_mul_cancel₀ (show k h ≠ 0 from
      inc_ne (curvature_nonzero h)),one_pow,one_mul,← inv_pow]
    ring
  have z := (ru.pow 2).add (rv.pow 2)
  rw [null] at z
  convert z using 1
  ring

end QSR.Integration.Ord.AxisField.Lower

