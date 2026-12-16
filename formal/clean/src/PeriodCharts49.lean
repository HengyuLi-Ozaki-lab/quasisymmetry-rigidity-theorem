import PeriodRiccati49

/-! Regularity of the time vector field in the two affine charts forces
quadratic speed. We need no input degree bound and work inside the same
analytic fraction field as the physical arclength measurements. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time
open QSR.Target QSR.LocalJet Third Polynomial
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

private theorem reverse_eval {F : Type} [Field F] [Algebra ℂ F]
    {x : F} (nx : x ≠ 0) (q : ℂ[X]) :
    aeval x q.reverse = aeval (x⁻¹) q * x ^ q.natDegree := by
  letI : Invertible (x⁻¹) := invertibleOfNonzero (inv_ne_zero nx)
  have e := eval₂_reverse_mul_pow (algebraMap ℂ F) (x⁻¹) q
  rw [invOf_eq_inv,inv_inv,inv_pow,← div_eq_mul_inv] at e
  rw [aeval_def,aeval_def]
  exact (div_eq_iff (pow_ne_zero _ nx)).mp e

theorem two_chart_degree {F : Type} [Field F] [Algebra ℂ F]
    {x : F} (tr : Transcendental ℂ x) {p q : ℂ[X]}
    (eq : aeval (x⁻¹) q = -(x⁻¹)^2 * aeval x p) :
    p.natDegree ≤ 2 := by
  have nx : x ≠ 0 := by
    rintro rfl
    exact tr isAlgebraic_zero
  have idn : p*X^q.natDegree = -(q.reverse*X^2) := by
    apply (transcendental_iff_injective.mp tr)
    simp only [map_mul,map_pow,aeval_X,map_neg,reverse_eval nx,eq]
    field_simp [nx]
  by_cases z : p = 0
  · simp [z]
  have bd : (p*X^q.natDegree).natDegree ≤ q.natDegree + 2 := by
    rw [idn,natDegree_neg]
    exact natDegree_mul_le.trans (Nat.add_le_add q.reverse_natDegree_le (natDegree_X_pow_le 2))
  rw [natDegree_mul_X_pow _ z] at bd
  omega

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {A : Data} {h : Ready u m} {P : ℝ} {x : K}

theorem parameter_transcendental (o : Obstruction h A P)
    (hk : k h ^ 2 ∈ IntermediateField.adjoin ℂ {x})
    (hj : j h ∈ IntermediateField.adjoin ℂ {x}) : Transcendental ℂ x := by
  intro alg
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have z := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {x})
  have mem := IntermediateField.mem_adjoin_simple_self ℂ x
  rw [z] at mem
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp mem
  exact parameter_ne o hk hj v hv.symm

theorem charts_quadratic (tr : Transcendental ℂ x)
    (reg : δ x ∈ Algebra.adjoin ℂ {x})
    (invreg : δ (x⁻¹) ∈ Algebra.adjoin ℂ {x⁻¹}) :
    ∃ a b c : ℂ, δ x = algebraMap ℂ K a * x^2 + algebraMap ℂ K b * x + algebraMap ℂ K c := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at reg invreg
  obtain ⟨p,hp⟩ := reg
  obtain ⟨q,hq⟩ := invreg
  change aeval x p = δ x at hp
  change aeval (x⁻¹) q = δ (x⁻¹) at hq
  have eq : aeval (x⁻¹) q = -(x⁻¹)^2 * aeval x p := by
    rw [hq,hp,Derivation.leibniz_inv,smul_eq_mul]
  have bd := two_chart_degree tr eq
  have e := congrArg (aeval x) (p.as_sum_range' 3 (by omega))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,← C_mul_X_pow_eq_monomial,
    map_add,map_zero,map_mul,map_pow,aeval_C,aeval_X,pow_one,pow_zero,zero_add,mul_one] at e
  refine ⟨p.coeff 2,p.coeff 1,p.coeff 0,?_⟩
  rw [← hp,e]
  ring

theorem two_chart_parameter (o : Obstruction h A P) (mem : x ∈ intrinsic h)
    (hk : k h ^ 2 ∈ IntermediateField.adjoin ℂ {x})
    (hj : j h ∈ IntermediateField.adjoin ℂ {x})
    (reg : δ x ∈ Algebra.adjoin ℂ {x})
    (invreg : δ (x⁻¹) ∈ Algebra.adjoin ℂ {x⁻¹}) :
    (∃ a b c : ℂ, δ x = algebraMap ℂ K a * x^2 + algebraMap ℂ K b * x + algebraMap ℂ K c ∧
      b^2 - 4*a*c = (frequency P)^2) ∧
    IntermediateField.adjoin ℂ {x} = IntermediateField.adjoin ℂ {circle P} ∧
    conjugateK (circle P) = (circle P)⁻¹ := by
  obtain ⟨a,b,c,dx⟩ := charts_quadratic (parameter_transcendental o hk hj) reg invreg
  obtain ⟨disc,field⟩ := quadratic_parameter o mem hk hj dx
  exact ⟨⟨a,b,c,dx,disc⟩,field,circle_conjugate P⟩

end QSR.Integration.Ord.AxisField.Time
