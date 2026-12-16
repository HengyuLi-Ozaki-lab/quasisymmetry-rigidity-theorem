import SlotsN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {d : ℕ}

theorem actualN1 (r : Remaining) (base : ∀ z ∈ FW1g h, z∈O)
    (st : Reduces O (k h)⁻¹ 0) (nu : U h≠0)
    (gx : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 1 1 0 (xkW1m h)) (gy : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 1 1 0 (ykW1m h)) :
    GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 4 0 (zkW1m h) ∧ GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 0 0 1 (W h) ∧
    GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 4 0 ((k h)⁻¹^2*(U h)⁻¹*V76 h+2) ∧
    ∀ (N M A : ℕ) (t : Term55), checkN1 N M A (Pack.runCode t) = true →
      GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 A 0 ((k h)⁻¹ ^ N * (U h)⁻¹^M * read55 h r t) := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have cc (z : ℂ) : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 0 0 0 (algebraMap ℂ K z) :=
    constN1 _ _ _ _ _ (co z) (Derivation.map_algebraMap δ z)
  have mw : W h∈O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : realInclusion m.a≠0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have gt := linearN1 (i:=0) (baseN1 _ _ _ (as_member st)) le_rfl gx.neg (tdotN1 h)
  have gz := linearN1 (i:=2) (zmemW1m O _ _ _) (by decide) (((gx.num 6).sub gy)) (zRateW1m nu)
  have gf : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 4 0 ((U h)⁻¹*k h^4) := by
    have v := (gz.mul ((cc (m.a:ℂ)).pow 2)).num 2
    convert v using 1
    change _=2*(zkW1m h*realInclusion m.a^2)
    unfold zkW1m
    field_simp <;> ring
  have eq : (k h)⁻¹^4*((U h)⁻¹*k h^4)=(U h)⁻¹ := by
    rw [mul_left_comm,←mul_pow,inv_mul_cancel₀ nk,one_pow,mul_one]
  have ge : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 4 0 (U h)⁻¹ := by
    have v := gf.mul (gt.pow 4)
    rwa [mul_comm _ ((k h)⁻¹^4),eq] at v
  let c := algebraMap ℂ K (m.a:ℂ)*algebraMap ℂ K (m.lam:ℂ)*((k h)⁻¹)^2 -
      (algebraMap ℂ K (m.a:ℂ))^2*((k h)⁻¹)^4
  have gc : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 0 0 0 c :=
    (((cc _).mul (cc _)).mul (gt.pow 2)).sub (((cc _).pow 2).mul (gt.pow 4))
  have law : δ (W h)+2*U h=c-W h^2-q68 h := by
    unfold c q68
    rw [inv_pow,inv_pow,←div_eq_mul_inv,←div_eq_mul_inv]
    linear_combination shear_law h
  have we : timeW1m (U h)⁻¹ (W h)+2=(U h)⁻¹*((c-q68 h)-W h^2) := by
    rw [timeW1m,show δ (W h)=c-W h^2-q68 h-2*U h by linear_combination law]
    linear_combination -2*inv_mul_cancel₀ nu
  obtain ⟨gw,dw⟩ := wN1 mw ge (gc.sub ((cc _).mul (cc _))) we
  have ged : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 1 1 0 (δ ((U h)⁻¹)) := by rw [etaRateW1m nu]; exact (gx.num 2).sub gy
  refine ⟨gz,gw,?_,liftN1 h r co gt gf eq (slotsN1 h r co gx ged gw dw)⟩
  convert ge.mul gc using 1
  rw [V76,mul_assoc ((k h)⁻¹^2),mul_left_comm _ _ (k h^2*S74 h),←mul_assoc ((k h)⁻¹^2),←mul_pow,inv_mul_cancel₀ nk,
    one_pow,one_mul,S74]
  unfold timeW1m at we
  linear_combination we

end QSR.Integration.Ord.AxisField.Lower
