import PeriodCircle49

/-! A time field parameter with quadratic vector field has a rigid
discriminant and generates the primitive circle field. The proof uses
only the actual arclength period, including for meromorphic parameters.
Existence of such a parameter is not presupposed by the main target. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {A : Data} {h : Ready u m} {P : ℝ} {x : K} {a b c : ℂ}

theorem affine_parameter (o : Obstruction h A P) (mem : x ∈ intrinsic h)
    (hk : k h ^ 2 ∈ IntermediateField.adjoin ℂ {x})
    (hj : j h ∈ IntermediateField.adjoin ℂ {x})
    (dx : δ x = algebraMap ℂ K b * x + algebraMap ℂ K c) :
    b^2 = (frequency P)^2 ∧
      IntermediateField.adjoin ℂ {x} = IntermediateField.adjoin ℂ {circle P} := by
  have bn : b ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_mul,zero_add] at dx
    have cz := intrinsic_exact o mem dx
    rw [cz,map_zero] at dx
    obtain ⟨v,hv⟩ := (constant_iff _).mp dx
    exact parameter_ne o hk hj v hv
  let y := x + algebraMap ℂ K (c/b)
  have same : IntermediateField.adjoin ℂ {y} = IntermediateField.adjoin ℂ {x} :=
    shift_field x (c/b)
  have ym : y ∈ intrinsic h := add_mem mem (IntermediateField.algebraMap_mem _ _)
  have dy : δ y = algebraMap ℂ K b * y := by
    unfold y
    rw [map_add,δ.map_algebraMap,add_zero,dx,mul_add,← map_mul,mul_div_cancel₀ _ bn]
  rw [← same] at hk hj ⊢
  refine ⟨?_,eigen_field o ym hk hj dy⟩
  have ny : y ≠ 0 := by simpa only [map_zero] using parameter_ne o hk hj 0
  have np : (P:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.period.pos.ne'
  rcases primitive_frequency o ym hk hj ny dy with pos | neg
  · exact congrArg (fun z : ℂ => z^2) ((eq_div_iff np).mpr pos)
  · have eq : b = -frequency P := by
      rw [frequency,← neg_div]
      exact (eq_div_iff np).mpr neg
    rw [eq,neg_sq]

private theorem quadratic_root (a b c : ℂ) (na : a ≠ 0) :
    ∃ r : ℂ, a*r^2+b*r+c = 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (n:=2) (by decide)
  refine ⟨(z-b)/(2*a),?_⟩
  field_simp [na]
  linear_combination (2*a^2)*hz

private theorem quadratic_change (r : ℂ) (hr : a*r^2+b*r+c = 0)
    (nx : x ≠ algebraMap ℂ K r)
    (dx : δ x = algebraMap ℂ K a * x^2 + algebraMap ℂ K b * x + algebraMap ℂ K c) :
    δ ((x+algebraMap ℂ K (-r))⁻¹) =
      algebraMap ℂ K (-(2*a*r+b)) * (x+algebraMap ℂ K (-r))⁻¹ + algebraMap ℂ K (-a) := by
  have hz : x - algebraMap ℂ K r ≠ 0 := sub_ne_zero.mpr nx
  have root := congrArg (algebraMap ℂ K) hr
  simp only [map_add,map_mul,map_pow,map_zero] at root
  rw [Derivation.leibniz_inv,smul_eq_mul,map_add,δ.map_algebraMap,add_zero,dx]
  simp only [map_neg,map_add,map_mul,map_ofNat,← sub_eq_add_neg]
  field_simp [hz]
  linear_combination -(x-algebraMap ℂ K r)*root

theorem quadratic_parameter (o : Obstruction h A P) (mem : x ∈ intrinsic h)
    (hk : k h ^ 2 ∈ IntermediateField.adjoin ℂ {x})
    (hj : j h ∈ IntermediateField.adjoin ℂ {x})
    (dx : δ x = algebraMap ℂ K a * x^2 + algebraMap ℂ K b * x + algebraMap ℂ K c) :
    b^2 - 4*a*c = (frequency P)^2 ∧
      IntermediateField.adjoin ℂ {x} = IntermediateField.adjoin ℂ {circle P} := by
  by_cases na : a = 0
  · rw [na,map_zero,zero_mul,zero_add] at dx
    rw [na,mul_zero,zero_mul,sub_zero]
    exact affine_parameter o mem hk hj dx
  obtain ⟨r,hr⟩ := quadratic_root a b c na
  let y := (x+algebraMap ℂ K (-r))⁻¹
  have same : IntermediateField.adjoin ℂ {y} = IntermediateField.adjoin ℂ {x} := by
    unfold y; rw [inverse_field,shift_field]
  have ym : y ∈ intrinsic h := inv_mem (add_mem mem (IntermediateField.algebraMap_mem _ _))
  have dy := quadratic_change r hr (parameter_ne o hk hj r) dx
  rw [← same] at hk hj ⊢
  obtain ⟨det,field⟩ := affine_parameter o ym hk hj dy
  refine ⟨?_,field⟩
  rw [← det]
  linear_combination -4*a*hr

end QSR.Integration.Ord.AxisField.Time
