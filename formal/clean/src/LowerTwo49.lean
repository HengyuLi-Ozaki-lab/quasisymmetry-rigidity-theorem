import LowerMeasured49

/-! The measured dimension-two alternatives without a dominance hypothesis. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

noncomputable def Positions := IntermediateField.adjoin ℂ (Set.range ![k h,W h])

theorem positions_mem : k h ∈ Positions h ∧ W h ∈ Positions h :=
  ⟨IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0 : Fin 2)),
   IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (1 : Fin 2))⟩

theorem recover_W {E : IntermediateField ℂ K} (lo : Positions h ≤ E)
    (dw : δ (W h) ∈ E) : U h ∈ E := by
  have hw := positions_mem h
  have n : algebraMap ℂ K (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  rw [shear,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero] at dw
  apply (shear_first h (lo hw.1) (lo hw.2)).2.mpr
  rw [← mul_div_cancel_left₀ (δ (j h)) n]
  exact div_mem dw (E.algebraMap_mem _)

theorem recover_by_X
    (alg : IsAlgebraic (IntermediateField.adjoin ℂ ({k h} : Set K)) (W h))
    (E : IntermediateField ℂ K) (lo : Positions h ≤ E) (hx : X h ∈ E) :
    L h 1 ≤ E := by
  have hk := lo (positions_mem h).1
  have hw := lo (positions_mem h).2
  have dk : δ (k h) ∈ E := by
    have nz : k h ≠ 0 := inc_ne (curvature_nonzero h)
    rw [← div_mul_cancel₀ (δ (k h)) nz]
    exact mul_mem hx hk
  have sub : IntermediateField.adjoin ℂ ({k h} : Set K) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hk)
  have dw := algebraic_derivative (d:=δ) sub
    (fun _ hv => Fiber.deriv_span sub (by rintro t (rfl : t = k h);exact dk) hv) hw alg
  exact recover_first h hk hw (recover_W h lo dw) hx

theorem constant_rate {E : IntermediateField ℂ K} {v : K} (hv : v ∈ E)
    (alg : IsAlgebraic ℂ v) : δ v ∈ E := by
  have le : IntermediateField.adjoin ℂ (∅ : Set K) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.empty_subset _)
  exact algebraic_derivative (d:=δ) le (fun _ hm => Fiber.deriv_span le (by simp) hm)
    hv (alg.tower_top _)

theorem recover_by_U (alg : IsAlgebraic ℂ (k h))
    (E : IntermediateField ℂ K) (lo : Positions h ≤ E) (hu : U h ∈ E) :
    L h 1 ≤ E := by
  have hk := lo (positions_mem h).1
  have hw := lo (positions_mem h).2
  exact recover_first h hk hw hu (div_mem (constant_rate hk alg) hk)

theorem need_fast (rank : Algebra.trdeg ℂ (L h 1) = 2)
    (dependent : ¬AlgebraicIndependent ℂ ![k h,W h])
    {z : K} (hz : z ∈ L h 1)
    (recov : ∀ E, Positions h ≤ E → z ∈ E → L h 1 ≤ E) :
    Transcendental (Positions h) z := by
  have lo : Positions h ≤ L h 1 := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact (first_coords h).1
    · exact (first_coords h).2.1
  intro alg
  have bad := (adjoin_step lo hz recov alg).le.trans (degree_drop (n:=1) dependent)
  rw [rank] at bad
  norm_num at bad

def CurvatureTwo : Prop :=
  AlgebraicIndependent ℂ ![k h,W h] ∧ FreePole (k h) ![W h] ∧
  FiniteOver (intrinsic h) (Positions h)

def FastTwo (c z : K) : Prop :=
  Transcendental (Positions h) z ∧ AlgebraicIndependent ℂ ![c,z] ∧
  (∃ O : ValuationSubring K, (∀ v ∈ Positions h, v ∈ O) ∧ z ∉ O ∧ Reduces O z⁻¹ 0) ∧
  FiniteOver (intrinsic h) (IntermediateField.adjoin ℂ (Set.range ![c,z]))

theorem make_fast_two (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 2)
    {c z : K} (mc : c ∈ Positions h) (hc : c ∈ L h 1) (hz : z ∈ L h 1)
    (tc : Transcendental ℂ c) (tz : Transcendental (Positions h) z) : FastTwo h c z := by
  have small : Algebra.trdeg ℂ (intrinsic h) ≤ 3 := rank.le.trans (by norm_num)
  have n : Algebra.trdeg ℂ (intrinsic h) = ↑(2:ℕ) := by simpa only [Nat.cast_ofNat] using rank
  have hi := Fiber.join_pair tc tz ⟨⟨c,mc⟩,rfl⟩
  obtain ⟨O,base,out⟩ := place_of_transcendental (Positions h) tz
  obtain ⟨e,one,_,zero⟩ := pole_inverse out
  refine ⟨tz,hi,⟨O,base,out,e,eq_inv_of_mul_eq_one_left one,zero⟩,
    actual_finite h r f rows mf small n hi ?_⟩
  intro i
  fin_cases i
  · exact hc
  · exact hz

theorem two_places (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 2) :
    CurvatureTwo h ∨
    (Transcendental ℂ (k h) ∧
      IsAlgebraic (IntermediateField.adjoin ℂ ({k h} : Set K)) (W h) ∧ FastTwo h (k h) (X h)) ∨
    (IsAlgebraic ℂ (k h) ∧ FastTwo h (W h) (U h)) := by
  by_cases cfg : AlgebraicIndependent ℂ ![k h,W h]
  · exact .inl ⟨cfg,two_curvature h r f rows mf rank cfg⟩
  right
  have dim := (real_rank h r f rows mf (rank.le.trans (by norm_num))).trans rank
  obtain ⟨hk,hw,hu,hx⟩ := first_coords h
  have mem := positions_mem h
  by_cases tk : Transcendental ℂ (k h)
  · have alg : IsAlgebraic (IntermediateField.adjoin ℂ ({k h} : Set K)) (W h) := by
      by_contra tw
      exact cfg (Fiber.join_pair tk tw
        ⟨⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)⟩,rfl⟩)
    have tx := need_fast h dim cfg hx (recover_by_X h alg)
    exact .inl ⟨tk,alg,make_fast_two h r f rows mf rank mem.1 hk hx tk tx⟩
  · have alg : IsAlgebraic ℂ (k h) := not_not.mp tk
    have tu := need_fast h dim cfg hu (recover_by_U h alg)
    have tw : Transcendental ℂ (W h) := by
      intro aw
      have mu : U h ∈ Positions h := recover_W h le_rfl (constant_rate mem.2 aw)
      exact tu (isAlgebraic_algebraMap (A:=K) (⟨_,mu⟩ : Positions h))
    exact .inr ⟨alg,make_fast_two h r f rows mf rank mem.2 hw hu tw tu⟩

end QSR.Integration.Ord.AxisField.Lower
