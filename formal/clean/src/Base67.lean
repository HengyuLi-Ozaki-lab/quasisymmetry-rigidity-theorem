import Assembly64
/-! The valued rational base. The coefficient field is not assumed to
be stable under D. The common multiplier is never differentiated. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
  {E L : IntermediateField ℂ F}

theorem polynomial_mem67 (t : F) (inc : ∀ x∈E, x ∈ O) (small : Reduces O t 0)
    (p : E[X]) : aeval t p ∈ O := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact inc _ a.2
  | add p q hp hq =>
    rw [map_add]
    exact O.toSubring.add_mem hp hq
  | monomial n a _ =>
    rw [map_mul,aeval_C,map_pow,aeval_X]
    exact O.toSubring.mul_mem (inc _ a.2) (O.pow_mem (Fast.as_member small) _)

/-- The image of the univariate evaluation homomorphism is a PID.
The displayed fraction property is in F and has nonzero denominator. -/
theorem polynomial_ring67 (t : F) (inc : ∀ x∈E, x ∈ O) (small : Reduces O t 0)
    (eq : L = (IntermediateField.adjoin E {t}).restrictScalars ℂ) :
    ∃ R : Subring F, IsDedekindDomain R ∧ (∀ x∈R, x ∈ L) ∧ (∀ x∈R, x ∈ O) ∧
      (∀ x∈L, ∃ a∈R, ∃ b∈R, b ≠ 0 ∧ x = a/b) := by
  let ev := (aeval t : E[X] →ₐ[E] F).toRingHom
  letI : IsPrincipalIdealRing ev.range :=
    IsPrincipalIdealRing.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective
  have le : E ≤ L := by
    rw [eq]
    exact fun z hz => (IntermediateField.adjoin E {t}).algebraMap_mem ⟨z,hz⟩
  have ht : t ∈ L := by
    rw [eq]
    exact IntermediateField.subset_adjoin E _ (Set.mem_singleton _)
  refine ⟨ev.range,inferInstance,?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact eval_in le ht p
  · rintro _ ⟨p,rfl⟩
    exact polynomial_mem67 t inc small p
  · intro x hx
    by_cases z : x = 0
    · exact ⟨0,ev.range.zero_mem,1,ev.range.one_mem,one_ne_zero,by rw [z,zero_div]⟩
    rw [eq] at hx
    obtain ⟨p,q,e⟩ := (IntermediateField.mem_adjoin_simple_iff E (α:=t) x).mp hx
    refine ⟨ev p,⟨p,rfl⟩,ev q,⟨q,rfl⟩,?_,e⟩
    intro f
    change aeval t q = 0 at f
    rw [f,div_zero] at e
    exact z e

/-- A nonzero element of the coefficient field is a unit at the chosen place. -/
theorem base_unit67 (inc : ∀ x∈E, x ∈ O) (a : E) (ha : a ≠ 0) :
    ∃ u : ResidueField O, u ≠ 0 ∧ Reduces O (algebraMap E F a) u := by
  let A := algebraMap E F a
  have hA : A ∈ O := inc _ a.property
  have iA : A⁻¹ ∈ O := inc _ (E.inv_mem a.property)
  have nz : A ≠ 0 := (_root_.map_ne_zero (algebraMap E F)).mpr ha
  have r := Reduces.self (⟨A,hA⟩ : O)
  have s := Reduces.self (⟨A⁻¹,iA⟩ : O)
  refine ⟨_,?_,r⟩
  intro e
  have h : Reduces O (A*A⁻¹) _ := r.mul s
  rw [mul_inv_cancel₀ nz,e,zero_mul] at h
  exact zero_ne_one (h.unique (Reduces.one O))

/-- Horner recursion peels off each power of t before treating a
nonzero constant term. The latter gives a unit by reduction. -/
theorem base_polynomial67 (D : Derivation ℂ F F) (μ t : F) (inc : ∀ x∈E, x ∈ O)
    (tn : t ≠ 0) (small : Reduces O t 0) (dt : μ*D t/t ∈ O)
    (de : ∀ x∈E, μ*D x ∈ O) (p : E[X]) :
    μ*D (aeval t p) ∈ O ∧ μ*D (aeval t p)/aeval t p ∈ O := by
  refine p.recOnHorner ?_ ?_ ?_
  · rw [map_zero,Derivation.map_zero,mul_zero,div_zero]
    exact ⟨O.zero_mem,O.zero_mem⟩
  · intro f a cf ha ih
    have q := polynomial_mem67 t inc small f.divX
    have z : Reduces O (aeval t f) 0 := by
      have e := f.divX_mul_X_add
      rw [cf,map_zero,add_zero] at e
      rw [← e,map_mul,aeval_X]
      simpa only [mul_zero] using (Reduces.self (⟨_,q⟩ : O)).mul small
    obtain ⟨u,nu,r⟩ := base_unit67 inc a ha
    have v := z.add r
    rw [zero_add] at v
    rw [map_add,aeval_C]
    have h : μ*D (aeval t f + algebraMap E F a) ∈ O := by
      rw [Derivation.map_add,mul_add]
      exact O.toSubring.add_mem ih.1 (de _ a.property)
    exact ⟨h,by rw [div_eq_mul_inv]; exact O.toSubring.mul_mem h (Fast.as_member (v.inv nu))⟩
  · intro f _ ih
    rw [map_mul,aeval_X]
    have z := Fast.as_member small
    have dt' : μ*D t ∈ O := by
      simpa only [div_mul_cancel₀ _ tn] using O.toSubring.mul_mem dt z
    constructor
    · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      convert O.toSubring.add_mem
        (O.toSubring.mul_mem (polynomial_mem67 t inc small f) dt')
        (O.toSubring.mul_mem z ih.1) using 1
      ring
    · by_cases h : aeval t f = 0
      · rw [h,zero_mul,div_zero]
        exact O.zero_mem
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      convert O.toSubring.add_mem ih.2 dt using 1
      field_simp
      ring

theorem base_log67 (D : Derivation ℂ F F) (μ t : F) (inc : ∀ x∈E, x ∈ O)
    (tn : t ≠ 0) (small : Reduces O t 0) (dt : μ*D t/t ∈ O)
    (de : ∀ x∈E, μ*D x ∈ O)
    (eq : L = (IntermediateField.adjoin E {t}).restrictScalars ℂ) :
    ∀ x∈L, μ*D x/x ∈ O := by
  intro x hx
  rw [eq] at hx
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E (α:=t) x).mp hx
  by_cases hp : aeval t p = 0
  · rw [hp,zero_div,div_zero]
    exact O.zero_mem
  by_cases hq : aeval t q = 0
  · rw [hq,div_zero,div_zero]
    exact O.zero_mem
  have poly := base_polynomial67 D μ t inc tn small dt de
  rw [deriv_div D _ _ hq]
  convert O.toSubring.sub_mem (poly p).2 (poly q).2 using 1
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower
