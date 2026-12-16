import StrongSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa

variable {r : Remaining} {d b : ℝ}

theorem realSolve (h : Ready u m) (b : ℝ) : conjugateK (solve h b)=solve h b := by
  rw [solve,corrected,relY]
  simp only [map_sub,map_mul,map_ofNat,realU,(realCoords0h h).2,conjugateK_delta,
    point_real,conjR0h]

theorem zero (rows : FieldRows h r) (ends : EndsW0j h) (pole : AllStrong h) (f : Finite h)
    (tk : Transcendental ℂ (k h)) (eq : sqU h=point h^2+realInclusion d)
    (eb : b=d-theta m r) :
    solve h b=0 ∧ scaleA m+d-b^2-2*b=0 := by
  have reg (O : ValuationSubring K) (co : ConstantsIn O) : solve h b∈O := by
    by_cases ik : k h∈O
    · obtain ⟨iz,ij⟩ := f O co ik
      have my := val_mem co ik iz
      have i := numeral co 2
      exact dif (prod (dif (in_x co ik iz) (regular co b)) (dif (prod i ij) my)) (prod i my)
    obtain ⟨w,_,v⟩ := receive rows ends co (pole O co ik) eq b eb
    exact as_member v
  obtain ⟨c,cc⟩ := real_of_regular (realSolve h b) reg
  obtain ⟨O,co,bad⟩ := place_over_field ℂ tk
  change ConstantsIn O at co
  obtain ⟨w,hw,z⟩ := receive rows ends co (pole O co bad) eq b eb
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  let s := 2*(scaleA m+d-b^2-2*b)
  have qu : w^2= -φ (m.a*m.b/2) := by
    change w^2= -putConstant co ((m.a*m.b/2:ℝ):ℂ)
    rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,map_div₀,map_ofNat]
    linear_combination hw/2
  rw [cc] at z
  have vc : φ c=w*φ s := (co.specialize (c:ℂ)).unique z
  have q := Static0z.separate φ (A:= -c) (B:=s) (half_pos m.laws.elliptic)
    qu (by rw [map_neg,vc,neg_add_cancel])
  have nc := neg_eq_zero.mp q.1
  exact ⟨by rw [cc,nc,map_zero],(mul_eq_zero.mp q.2).resolve_left (by norm_num)⟩

theorem relation (eq : sqU h=point h^2+realInclusion d) (z : solve h b=0) :
    (2*q68 h)*pol (realInclusion d) (realInclusion (scaleA m)) (point h) =
      (point h-realInclusion b)^2*(jet h)^2 := by
  have q : (point h-realInclusion b)*jet h=2*valY h := sub_eq_zero.mp z
  rw [←mul_pow,q,relY,pol,←eq,←norm_eq]
  linear_combination -2*form h

theorem exclusion (rows : FieldRows h r) (ends : EndsW0j h)
    (tk : Transcendental ℂ (k h)) (pole : AllStrong h) (f : Finite h) : False := by
  obtain ⟨d,eq⟩ := quadratic rows ends pole f
  let b := d-theta m r
  obtain ⟨z,y⟩ := zero rows ends pole f tk eq (b:=b) rfl
  have n : scaleA m ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 m.a_ne))
    (pow_ne_zero 3 m.laws.elliptic.ne')
  apply atDouble (2*q68 h) (mul_ne_zero (by norm_num) (nz h)) d (scaleA m) b
    (pointTrans eq tk) _ (relation eq z) _ n y
  · intro O co ix
    have ik := at_finite eq co ix
    obtain ⟨iz,ij⟩ := f O co ik
    exact dif (prod (numeral co 2) ij) (val_mem co ik iz)
  · intro O co
    rw [mul_inv_rev]
    exact prod (ci h co) (reciprocal co 2)

theorem obstruction (rows : FieldRows h r) (ends : EndsW0j h)
    (tk : Transcendental ℂ (k h)) (pole : AllStrong h) :
    ∃ O : ValuationSubring K, ConstantsIn O ∧ k h∈O ∧ (Z₀ h∉O ∨ δ (point h)∉O) := by
  by_contra bad
  apply exclusion rows ends tk pole
  intro O co ik
  exact ⟨Classical.byContradiction fun iz => bad ⟨O,co,ik,.inl iz⟩,
    Classical.byContradiction fun ij => bad ⟨O,co,ik,.inr ij⟩⟩

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
