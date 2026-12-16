import Frame0af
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

open EndW0r

theorem calm (g : Place h O e ν) : e*torque h ∈ O := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have na : realInclusion m.a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have two : (2:K)∈O := by simpa only [map_ofNat] using g.co (2:ℂ)
  have inv : (2*realInclusion m.a)⁻¹∈O := by
    simpa only [map_inv₀,map_mul,map_ofNat] using g.co ((2*(m.a:ℂ))⁻¹)
  have low : q68 h ∈ O := O.toSubring.mul_mem (g.co _) (g.co _)
  have ia : realInclusion m.a ∈ O := g.co _
  have il : realInclusion m.lam ∈ O := g.co _
  have df : e*δ (mass h)∈O := as_member (g.still _ (Time0s.mass_mem h) g.my)
  have lhs : e*torque h =
    ((2*(e*X h)*mass h + e*(realInclusion m.a*realInclusion m.lam)) -
      (e*(k h)⁻¹^2*(realInclusion m.a)^2 + e*W h*mass h) -
      e*k h^2*q68 h - e*δ (mass h))*(2*realInclusion m.a)⁻¹ := by
    have l : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
        2*(realInclusion m.a*torque h/k h^2) := shear_law h
    rw [Time0t.dm]
    unfold mass Time0t.U₀
    field_simp at l ⊢
    apply mul_right_cancel₀ (pow_ne_zero 4 nk)
    linear_combination e*l
  rw [lhs]
  exact O.toSubring.mul_mem (O.toSubring.sub_mem
    (O.toSubring.sub_mem (O.toSubring.sub_mem
      (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem two (as_member g.hx)) g.my)
        (O.toSubring.mul_mem (as_member g.te) (O.toSubring.mul_mem ia il)))
      (O.toSubring.add_mem (O.toSubring.mul_mem (as_member g.se) (O.pow_mem ia 2))
        (O.toSubring.mul_mem (as_member g.hw) g.my)))
      (O.toSubring.mul_mem (O.toSubring.mul_mem (as_member g.te) (O.pow_mem (as_member g.hk) 2)) low))
    df) inv

theorem top (r : Remaining) (rows : FieldRows h r)
    (g : Place h O e ν) : ∃ v, Reduces O (e*torque h) v ∧ v^2+ν^2=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨v,hv⟩ : ∃ v, Reduces O (e*torque h) v := ⟨_,Reduces.self (⟨_,calm g⟩:O)⟩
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
  have red := reduceLead g.hw g.hx (go xt g 1).value (go xt g 2).value hv
    (go tt g 1).value (go tt g 2).value
  have zz := red.unique h1
  refine ⟨v,hv,?_⟩

  have pos : 0<2*ν+3 := by linarith [g.pos]
  have nz : ((2*ν+3:ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr pos.ne'
  push_cast at nz
  apply mul_left_cancel₀ (mul_ne_zero (show (8:ResidueField O)≠0 by norm_num) nz)
  simp only [r1,r2] at zz
  unfold curveLead at zz
  linear_combination zz

end QSR.Integration.Ord.AxisField.Lower.Small0af
