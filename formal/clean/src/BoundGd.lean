import UseLGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc Time0s
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

theorem high (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι)
    (nv : Vt h i≠0) (sm : Reduces O (e/Vt h i) 0) :
    Reduces O (e^3*(Vt h i)⁻¹*resLAt h r i) 0 := by
  have ne := f.ne
  by_cases mv : Vt h i∈O
  · by_cases inv : (Vt h i)⁻¹∈O
    · refine resL_Mid r rows f ?_ inv
      refine shifted_frame r f _ _ f.te (.inr ⟨rfl,rfl⟩) (mul_one _).symm ?_ ?_
      · simpa only [zpow_one,mul_one] using as_member f.hx
      · simpa only [zpow_zero,one_mul] using mv
    have sv := (small_iff nv).mpr inv
    have eq : e=Vt h i*(e/Vt h i) := by field_simp
    refine resL_Near r rows f ?_ eq (by field_simp;ring) sm
    refine shifted_frame r f _ _ sv (.inl sm) eq ?_ ?_
    · simpa only [zpow_one,←eq] using as_member f.hx
    · change (Vt h i)^(-1:ℤ)*(e/Vt h i)^(0:ℤ)*Vt h i∈O
      rw [zpow_neg_one,zpow_zero,mul_one,inv_mul_cancel₀ nv];exact O.one_mem
  have iv : Reduces O (Vt h i)⁻¹ 0 := (small_iff (inv_ne_zero nv)).mpr (by rwa [inv_inv])
  have eq : e=e*Vt h i*(Vt h i)⁻¹ := by field_simp
  refine resL_Far r rows f ?_ eq (by field_simp;ring) sm
  refine shifted_frame r f _ _ f.vv (.inl iv) eq ?_ ?_
  · simpa only [zpow_one,←eq] using as_member f.hx
  · change (e*Vt h i)^(0:ℤ)*((Vt h i)⁻¹)^(1:ℤ)*Vt h i∈O
    rw [zpow_zero,zpow_one,one_mul,inv_mul_cancel₀ nv];exact O.one_mem

theorem bound (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι) :
    Vt h i/e∈O := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  by_contra bad
  have ne := f.ne
  have nv : Vt h i≠0 := by
    intro hz; rw [hz,zero_div] at bad;exact bad O.zero_mem
  have sm : Reduces O (e/Vt h i) 0 := (small_iff (div_ne_zero ne nv)).mpr (by rwa [inv_div])
  obtain ⟨v,rv⟩ : ∃ v, Reduces O (e*δ (Vt h i)/Vt h i) v :=
    ⟨_,Reduces.self (⟨_,f.lg _ f.mv⟩:O)⟩
  have rt : ReadAt h O e (Vt h i)⁻¹ (Vt h i) v 1 := by
    refine ⟨inv_mem f.mv,inv_ne_zero nv,f.mv,?_,by rw [inv_mul_cancel₀ nv];exact Reduces.one O⟩
    convert rv.neg using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  have left : PosIW1i (1-v) := by
    have ds : Reduces O (e*δ (e*Vt h i)/(e*Vt h i)) (-1+v) := by
      convert f.de.add rv using 1
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      field_simp
      ring
    rw [show 1-v= -(-1+v) by ring]
    exact f.strict _ (mul_mem f.me f.mv) (mul_ne_zero ne nv) f.vv _ ds
  have right : PosIW1i (1+v) := by
    have ds : Reduces O (e*δ (e/Vt h i)/(e/Vt h i)) (-1-v) := by
      convert f.de.sub rv using 1
      rw [div_eq_mul_inv e (Vt h i),Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,smul_eq_mul]
      field_simp
      ring
    rw [show 1+v= -(-1-v) by ring]
    exact f.strict _ (div_mem f.me f.mv) (div_ne_zero ne nv) sm _ ds
  have na : putConstant f.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact first na f.nz f.sqi left right (resL_value f r rt (high r rows f nv sm))

end QSR.Integration.Ord.AxisField.Lower.ShearGd
