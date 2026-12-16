import Fast0ac
import Lead0ac
import Upper0ac
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e V Z : K} {ν : ℚ}

theorem r1 {D : Type} [Field D] (d : D) : rf d 1=d := by
  change (d+((0:ℕ):D))*1=d
  rw [Nat.cast_zero,add_zero,mul_one]

theorem r2 {D : Type} [Field D] (d : D) : rf d 2=(d+1)*d := by
  change (d+((1:ℕ):D))*rf d 1=(d+1)*d
  rw [r1,Nat.cast_one]

theorem bound (r : Remaining) (rows : FieldRows h r)
    (g : Place h O e ν) : e*torque h∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_contra h0
  let t := (e*torque h)⁻¹
  let z := e^2*torque h/k h^2
  obtain ⟨nt,nz,st,sz,eq,a,ha,tt⟩ := large g h0
  change k h^2*z*t=e at eq
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have f : Frame O (k h) z t (wt (-1) 2 2) (wt 0 1 1) (wt 0 1 2) (symbolW0q h r) := by
    rw [←unslot]
    refine frame r g g.hk sz st nk nz nt ?_ ?_ (as_member g.hw) ?_ (torsion_mem h)
    · rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
    · rw [zpow_one,zpow_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2]
      exact eq
    · rw [show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,zpow_one,show t^(2:ℤ)=t^2 from zpow_natCast _ 2,
        pow_two t,← mul_assoc,eq]
      exact as_member tt.value
  have c := (runCode_spec h r headFast).plus (correctR r rows).neg
  rw [neg_zero,add_zero] at c
  have h1 := f.transfer c testFast
  have eq' : k h^(8:ℤ)*z^(4:ℤ)*t^(6:ℤ)=e^2*(e*t)^2 := by
    rw [show k h^(8:ℤ)=k h^8 from zpow_natCast _ 8,show z^(4:ℤ)=z^4 from zpow_natCast _ 4,
        show t^(6:ℤ)=t^6 from zpow_natCast _ 6,←eq]
    ring
  rw [eq',curveFast_read] at h1
  have red := reduceFast g.hw g.hx tt.value (tt.run g 1).value (tt.run g 2).value
  have zz := red.unique h1
  have na : (4*(4*(a+1)+1)*(a+1+ν-1):ℚ)≠0 := by
    rw [show a+1+ν-1=a+ν by ring]
    have := g.pos
    positivity
  have stp : ((4*(4*(a+1)+1)*(a+1+ν-1):ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr na
  apply stp
  push_cast
  simp only [r1,r2] at zz
  unfold curveFast at zz
  linear_combination zz

theorem top (r : Remaining) (rows : FieldRows h r)
    (g : Place h O e ν) : ∃ v, Reduces O (e*torque h) v ∧ v^2+(1-ν)^2=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨v,hv⟩ : ∃ v, Reduces O (e*torque h) v := ⟨_,Reduces.self (⟨_,bound r rows g⟩:O)⟩
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  let t := e*(k h)⁻¹^2
  have nt : t≠0 := mul_ne_zero g.ne (pow_ne_zero _ (inv_ne_zero nk))
  have eq : k h^2*t=e := by unfold t;field_simp
  have f : Frame O (k h) t (k h) (wt (-1) 2 2) (wt 0 1 1) (wt 0 0 0) (symbolW0q h r) := by
    rw [←unslot]
    refine frame r g g.hk g.se g.hk nk nt nk ?_ ?_ (as_member g.hw) ?_ (torsion_mem h)
    · rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
    · rw [zpow_one,zpow_zero,mul_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2]; exact eq
    · rw [zpow_one,zpow_zero,mul_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,eq]
      exact as_member hv
  have c := (runCode_spec h r headLead).plus (correctR r rows).neg
  rw [neg_zero,add_zero] at c
  have h1 := f.transfer c testLead
  have eq' : k h^(8:ℤ)*t^(4:ℤ)*k h^(0:ℤ)=e^4 := by
    rw [show k h^(8:ℤ)=k h^8 from zpow_natCast _ 8,show t^(4:ℤ)=t^4 from zpow_natCast _ 4,
        zpow_zero,←eq]
    ring
  rw [eq',curveLead_read] at h1
  have xt := simple g (xmem h) g.hx
  have tt := simple g (torsion_mem h) hv
  have red := reduceLead g.hw g.hx (xt.run g 1).value (xt.run g 2).value hv
    (tt.run g 1).value (tt.run g 2).value
  have zz := red.unique h1
  refine ⟨v,hv,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (show (20:ResidueField O)≠0 by norm_num)
    (Rat.cast_ne_zero.mpr g.pos.ne' : (ν:ResidueField O)≠0))
  simp only [r1,r2] at zz
  unfold curveLead at zz
  linear_combination zz
end QSR.Integration.Ord.AxisField.Lower.Triple0ac
