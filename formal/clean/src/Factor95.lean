import Assembly94
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
 {η : K}

noncomputable def left95 := 2*realInclusion m.a*(X h-W h)
noncomputable def right95 := (k h)^2*S74 h-(realInclusion m.a)^2*((k h)^2)⁻¹
noncomputable def big95 (i : ℂ) := left95 h+algebraMap ℂ K i*right95 h
noncomputable def little95 (i : ℂ) := left95 h-algebraMap ℂ K i*right95 h

/-- Choose the sign of the constant complex root by its residue. The small
factor inherits its lower bound from the exact product in the intrinsic field. -/
theorem factor95 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    {w b s : ResidueField O} (hw : Reduces O (W h) w)
    (hb : Reduces O ((X h)⁻¹ / (k h)⁻¹^2) b) (nb : b ≠ 0)
    (hs : Reduces O (S74 h) s) (null : (2*putConstant co (m.a:ℂ)/b)^2+s^2=0)
    (size : Size94 h r O η) :
    let x := 2*putConstant co (m.a:ℂ)/b
    ∃ i : ℂ, i^2 = -1 ∧ putConstant co i * s = x ∧
      big95 h i ∈ intrinsic h ∧ little95 h i ∈ intrinsic h ∧
      big95 h i * little95 h i = disc94 h r ∧ big95 h i ≠ 0 ∧ little95 h i ≠ 0 ∧
      Reduces O ((k h)⁻¹^2*big95 h i) (2*x) ∧ Reduces O ((k h)⁻¹^2*little95 h i) 0 ∧
      η / ((k h)⁻¹^2*little95 h i) ∈ O := by
  intro x
  letI : CharZero (ResidueField O) := co.characteristic
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nx : x ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero na) nb
  have root : ∃ i : ℂ, i^2 = -1 ∧ putConstant co i * s = x := by
    have sq : (putConstant co Complex.I * s)^2 = x^2 := by
      rw [mul_pow,← map_pow,Complex.I_sq,map_neg,map_one]
      change x^2+s^2=0 at null
      linear_combination -null
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · exact ⟨Complex.I,Complex.I_sq,e⟩
    · exact ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],by rw [map_neg,neg_mul,e,neg_neg]⟩
  obtain ⟨i,ii,si⟩ := root
  have disc : disc94 h r = (left95 h)^2+(right95 h)^2 := by
    obtain ⟨s₁,x₁,w₁,_⟩ := readS74 h r
    rw [pow_two (left95 h),pow_two (right95 h)]
    unfold left95 right95
    rw [← s₁,← x₁,← w₁]
    rfl
  have prod : big95 h i * little95 h i = disc94 h r := by
    rw [disc,big95,little95,← sq_sub_sq,mul_pow,← map_pow,ii,map_neg,map_one,neg_one_mul,sub_neg_eq_add]
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have ma : realInclusion m.a ∈ intrinsic h := (intrinsic h).algebraMap_mem (m.a:ℂ)
  have mk : (k h)^2 ∈ intrinsic h := pow_mem (intrinsic_jets h 0).1 2
  have mu : left95 h ∈ intrinsic h := mul_mem (mul_mem (natCast_mem _ 2) ma)
    (sub_mem (l (first_coords h).2.2.2) (l (first_coords h).2.1))
  have mv : right95 h ∈ intrinsic h := sub_mem (mul_mem mk (mem74 h).1)
    (mul_mem (pow_mem ma 2) (inv_mem mk))
  have mi := mul_mem ((intrinsic h).algebraMap_mem i) mv
  have ra : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize (m.a:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ru : Reduces O ((k h)⁻¹^2*left95 h) x := by
    have lead := hb.inv nb
    rw [inv_div,div_inv_eq_mul] at lead
    have small := (st.pow 2).mul hw
    rw [show (0:ResidueField O)^2=0 by norm_num,zero_mul] at small
    have q := (two.mul ra).mul (lead.sub small)
    rw [sub_zero,← div_eq_mul_inv] at q
    convert q using 1
    unfold left95
    ring
  have rv : Reduces O ((k h)⁻¹^2*right95 h) s := by
    have small := (ra.pow 2).mul (st.pow 4)
    rw [show (0:ResidueField O)^4=0 by norm_num,mul_zero] at small
    have q := hs.sub small
    rw [sub_zero] at q
    convert q using 1
    unfold right95
    rw [mul_sub,← mul_assoc,← mul_pow,inv_mul_cancel₀ (show k h ≠ 0 from
      inc_ne (curvature_nonzero h)),one_pow,one_mul,← inv_pow]
    ring
  have vi := (co.specialize i).mul rv
  rw [si, mul_left_comm] at vi
  have large : Reduces O ((k h)⁻¹^2*big95 h i) (2*x) := by
    rw [big95,mul_add,two_mul]
    exact ru.add vi
  have small : Reduces O ((k h)⁻¹^2*little95 h i) 0 := by
    rw [little95,mul_sub]
    simpa only [sub_self] using ru.sub vi
  have unit := large.nonzero (mul_ne_zero two_ne_zero nx)
  have nz : big95 h i * little95 h i ≠ 0 := prod.symm ▸ size.2.1
  refine ⟨i,ii,si,add_mem mu mi,sub_mem mu mi,prod,left_ne_zero_of_mul nz,
    right_ne_zero_of_mul nz,large,small,?_⟩
  have scaled : (k h)⁻¹^4 * disc94 h r =
      ((k h)⁻¹^2*big95 h i) * ((k h)⁻¹^2*little95 h i) := by
    rw [← prod]
    ring
  have q := O.mul_mem _ _ (as_member large) size.2.2.2
  rwa [scaled,← mul_div_assoc,mul_div_mul_left _ _ unit] at q

end QSR.Integration.Ord.AxisField.Lower

