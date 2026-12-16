import Row88
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K}

theorem cap88 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (prior : ∀ i, i≤5 → PairBound84 h O τ i)
    (sy : Reduces O (vt83 h 0) 0) (six : PairMem84 h O τ γ 6) :
    Cap84 O 6 6 (k h)⁻¹ (beta83 h) τ γ (symbol55 h r) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : realInclusion m.a ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ia : (realInclusion m.a)⁻¹ ∈ O := by
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O
    rw [← map_inv₀]; exact co _
  have ca : (2*realInclusion m.a)⁻¹ ∈ O := by
    change (2*algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O
    have t := co ((2*(m.a:ℂ))⁻¹)
    rwa [map_inv₀,map_mul,map_ofNat] at t
  have low : ∀ i, i≤4+1 → Duo84 h O τ 1 4 4 i := by
    intro i hi
    simp only [Duo84,one_pow,one_mul]
    exact ⟨(prior i hi).1,(prior i hi).2,by simp⟩
  have sl := cap84 h r co st g hw hu (by decide) le_rfl low sy
  intro i hi _
  by_cases lim : speed77 i ≤ 5
  · have e := sl i hi lim
    have z : band84 6 i = 0 := if_neg (by omega)
    simp only [z,pow_zero,one_pow,mul_one] at e ⊢
    exact ⟨e.1,fun t => e.2 (by simpa [tiny84] using t)⟩
  have b : i=34 ∨ i=35 := by
    unfold speed77 speed70 mark77 at lim
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at lim
    split_ifs at lim <;> omega
  rcases b with rfl|rfl
  · refine ⟨?_,fun h => by contradiction⟩
    change (k h)⁻¹^3 * beta83 h ^ 1 * τ^6 * γ^1 * δ^[7] (k h) ∈ O
    have eq : (k h)⁻¹^2*beta83 h = eps83 h := mul_div_cancel₀ _ (pow_ne_zero _ (inv_ne_zero kn))
    have m₀ := O.toSubring.mul_mem ca six.1
    unfold hz83 at m₀
    rw [← eq] at m₀
    convert m₀ using 1
    field_simp
    ring
  · refine ⟨?_,fun h => by contradiction⟩
    change (k h)⁻¹^0 * beta83 h ^ 1 * τ^6 * γ^1 * δ^[7] (Third.j h) ∈ O
    have m₀ := O.toSubring.mul_mem ia six.2
    unfold vt83 at m₀
    have rate : realInclusion m.a * δ^[7] (Third.j h) = δ^[7] (W h) := scaled_rates68 h 7
    rw [← rate] at m₀
    convert m₀ using 1
    field_simp
    ring

end QSR.Integration.Ord.AxisField.Lower
