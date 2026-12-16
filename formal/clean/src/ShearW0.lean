import LowW0
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

theorem shearSlotsW0 (r : Remaining) (co : ConstantsIn O) (nj : j h ≠ 0)
    (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O) :
    ∀ i : ℕ, i < 36 → (k h)⁻¹ ^ wt68 i * (j h)⁻¹ ^ wtjW0 i * symbol55 h r i ∈ O := by
  have kjet (n : ℕ) : (k h)⁻¹ ^ 1 * (j h)⁻¹ ^ 0 * δ^[n] (k h) ∈ O := by
    rw [pow_one,pow_zero,mul_one]
    exact normalized_k68 h reg n
  have jjet (n : ℕ) : (k h)⁻¹ ^ 0 * (j h)⁻¹ ^ 1 * δ^[n] (j h) ∈ O := by
    rw [pow_zero,one_mul,pow_one]
    induction n with
    | zero =>
      change (j h)⁻¹ * j h ∈ O
      rw [inv_mul_cancel₀ nj]
      exact O.one_mem
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact diff_scaled68 h reg (seeds δ (k h) (j h) n).2 ih
  have re (z : ℝ) : (k h)⁻¹ ^ 0 * (j h)⁻¹ ^ 0 * realInclusion z ∈ O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact co _
  intro i hi
  interval_cases i
  · exact kjet 0
  · exact jjet 0
  · exact re m.a
  · exact re m.b
  · exact re m.lam
  · exact re r.K₀
  · exact re (r.p₂ 0)
  · exact re (r.p₂ 1)
  · exact re (r.p₂ 2)
  · exact re (r.m₂ 0)
  · exact re (r.m₂ 1)
  · exact re (r.m₂ 2)
  · exact re (r.f₃ 0)
  · exact re (r.f₃ 1)
  · exact re (r.f₃ 2)
  · exact re (r.f₃ 3)
  · exact re r.n₂
  · exact kjet 1
  · exact kjet 2
  · exact kjet 3
  · exact kjet 4
  · exact kjet 5
  · exact kjet 6
  · exact jjet 1
  · exact jjet 2
  · exact jjet 3
  · exact jjet 4
  · exact jjet 5
  · exact jjet 6
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kjet 7
  · exact jjet 7


/-- This step has no dimension hypothesis. Regular logarithmic derivatives
together with k⁻¹ integral already prohibit a pole of the shear. -/
theorem shearRegularW0 (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (ik : (k h)⁻¹ ∈ O) (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O) :
    j h ∈ O ∧ W h ∈ O := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have sj : j h ∈ O := by
    by_contra out
    obtain ⟨e,one,_,tiny⟩ := pole_inverse out
    have sm : Reduces O (j h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left one,tiny⟩
    have nj : j h ≠ 0 := fun eq => out (eq.symm ▸ O.zero_mem)
    have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
    have low := lowW0 h r co ik sm (shearSlotsW0 h r co nj reg) 4 6 remainderW0 checkP_W0
    change Reduces O ((k h)⁻¹^4 * (j h)⁻¹^6 * (read55 h r (.lit 2) * read55 h r originalP59 -
      (realInclusion m.a)^3 * (k h)^4 * (j h)^6)) 0 at low
    have eq : (k h)⁻¹^4 * (j h)⁻¹^6 * ((realInclusion m.a)^3 * (k h)^4 * (j h)^6) =
        (realInclusion m.a)^3 := by field_simp; ring
    have vanish : read55 h r originalP59 = 0 := rowP_zero h r rows
    rw [vanish,mul_zero,zero_sub,mul_neg,eq] at low
    exact (neg_ne_zero.mpr (pow_ne_zero 3
      ((map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))))
      (((co.specialize (m.a:ℂ)).pow 3).neg.unique low)
  exact ⟨sj,by rw [shear h]; exact O.toSubring.mul_mem (co _) sj⟩

end QSR.Integration.Ord.AxisField.Lower
