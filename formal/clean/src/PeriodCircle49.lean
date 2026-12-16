import PeriodGenerator49

/-! Rigidity of a multiplicative time parameter. Any eigenfunction
carrying k² and shear generates the field of the first circle harmonic.
This includes parameters which need to be inverted or rescaled. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

noncomputable def frequency (P : ℝ) : ℂ := (2*(Real.pi:ℂ)*Complex.I)/(P:ℂ)
noncomputable def circle (P : ℝ) : K := inc (wave (frequency P))

theorem wave_neg (c : ℂ) : inc (wave (-c)) = (inc (wave c))⁻¹ := by
  have e : wave c * wave (-c) = 1 := by
    apply Subtype.ext
    funext t
    change Complex.exp (c*(t:ℂ))*Complex.exp (-c*(t:ℂ)) = 1
    rw [← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero]
  exact eq_inv_of_mul_eq_one_right (by rw [← map_mul,e,map_one])

theorem circle_conjugate (P : ℝ) : conjugateK (circle P) = (circle P)⁻¹ := by
  have h : starRingEnd ℂ (frequency P) = -frequency P := by
    simp only [frequency,map_div₀,map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal,
      mul_neg,neg_div]
  rw [circle,conjugateK_inc,← wave_neg]
  apply congrArg inc
  apply Subtype.ext
  funext t
  change starRingEnd ℂ (Complex.exp (frequency P*(t:ℂ))) = Complex.exp (-frequency P*(t:ℂ))
  rw [← Complex.exp_conj,map_mul,h,Complex.conj_ofReal]

theorem inverse_field (x : K) :
    IntermediateField.adjoin ℂ {x⁻¹} = IntermediateField.adjoin ℂ {x} := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (inv_mem (IntermediateField.mem_adjoin_simple_self ℂ x))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ x⁻¹)

theorem shift_field (x : K) (a : ℂ) :
    IntermediateField.adjoin ℂ {x+algebraMap ℂ K a} = IntermediateField.adjoin ℂ {x} := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (add_mem (IntermediateField.mem_adjoin_simple_self ℂ x) (IntermediateField.algebraMap_mem _ a))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    have e := IntermediateField.mem_adjoin_simple_self ℂ (x+algebraMap ℂ K a)
    simpa only [add_sub_cancel_right] using sub_mem e (IntermediateField.algebraMap_mem _ a)

theorem scale_field (x : K) {a : ℂ} (ha : a ≠ 0) :
    IntermediateField.adjoin ℂ {algebraMap ℂ K a*x} = IntermediateField.adjoin ℂ {x} := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (mul_mem (IntermediateField.algebraMap_mem _ a) (IntermediateField.mem_adjoin_simple_self ℂ x))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    have e := IntermediateField.mem_adjoin_simple_self ℂ (algebraMap ℂ K a*x)
    have z : algebraMap ℂ K a ≠ 0 := (map_ne_zero _).mpr ha
    simpa only [inv_mul_cancel_left₀ z] using mul_mem (inv_mem
      (IntermediateField.algebraMap_mem (IntermediateField.adjoin ℂ {algebraMap ℂ K a*x}) a)) e

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {A : Data} {h : Ready u m} {P : ℝ} {x : K} {c : ℂ}

theorem parameter_ne (o : Obstruction h A P)
    (hk : k h ^ 2 ∈ IntermediateField.adjoin ℂ {x})
    (hj : j h ∈ IntermediateField.adjoin ℂ {x})
    (v : ℂ) : x ≠ algebraMap ℂ K v := by
  intro e
  have per : Returns (P/2) x := by
    rw [e,← inc.commutes]
    exact returns_regular _ (fun t => rfl)
  have pos := o.period.pos
  have le : P ≤ P/2 := o.period.least.2 ⟨squared_return per hk hj,half_pos pos⟩
  linarith

theorem eigen_field (o : Obstruction h A P) (mem : x ∈ intrinsic h)
    (hk : k h ^ 2 ∈ IntermediateField.adjoin ℂ {x})
    (hj : j h ∈ IntermediateField.adjoin ℂ {x})
    (dx : δ x = algebraMap ℂ K c * x) :
    IntermediateField.adjoin ℂ {x} = IntermediateField.adjoin ℂ {circle P} := by
  have nx : x ≠ 0 := by simpa only [map_zero] using parameter_ne o hk hj 0
  have s := primitive_frequency o mem hk hj nx dx
  obtain ⟨v,e⟩ := eigen_wave dx
  have nv : v ≠ 0 := by
    rintro rfl
    exact nx (by rw [e,map_zero,zero_mul])
  have np : (P:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.period.pos.ne'
  rw [e,scale_field _ nv]
  rcases s with pos | neg
  · have eq : c = frequency P := (eq_div_iff np).mpr pos
    rw [eq,circle]
  · have eq : c = -frequency P := by
      rw [frequency,← neg_div]
      exact (eq_div_iff np).mpr neg
    rw [eq,wave_neg,inverse_field,circle]

end QSR.Integration.Ord.AxisField.Time
