import Mono86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ σ : K} {n j : ℕ}

def Divided86 (O : ValuationSubring K) (τ σ : K) : Prop :=
    ∀ i, i≤5 →
      τ^i * hz83 h i / σ^(if 2 ≤ i then 1 else 0) ∈ O ∧
      τ^i * vt83 h i / σ^(if 2 ≤ i then 1 else 0) ∈ O

theorem cap86 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (nx : X h ≠ 0) (pairs : Divided86 h O τ σ) :
    Cap86 O (k h)⁻¹ (beta83 h) τ σ (symbol55 h r) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : realInclusion m.a ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ia : (realInclusion m.a)⁻¹ ∈ O := by
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O
    rw [← map_inv₀]; exact co _
  have ca : (2*realInclusion m.a)⁻¹ ∈ O := by
    change (2*algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O
    have e := co ((2*(m.a:ℂ))⁻¹)
    rwa [map_inv₀,map_mul,map_ofNat] at e
  have hor (i : ℕ) (hi : i≤5) :
      (k h)⁻¹ ^ 3 * beta83 h ^ 1 * τ^i * δ^[i+1] (k h) /
        σ^(if 2 ≤ i then 1 else 0) ∈ O := by
    have norm := (normalized84 h nx).2.1 i
    have e := O.toSubring.mul_mem ca (pairs i hi).1
    rw [← norm] at e
    unfold hor81 at e
    convert e using 1
    rw [← mul_div_assoc]
    congr 1
    field_simp
    ring
  have ver (i : ℕ) (hi : i≤5) :
      (k h)⁻¹ ^ 0 * beta83 h ^ 1 * τ^i * δ^[i+1] (Third.j h) /
        σ^(if 2 ≤ i then 1 else 0) ∈ O := by
    have e := O.toSubring.mul_mem ia (pairs i hi).2
    have rate : realInclusion m.a * δ^[i+1] (Third.j h) = δ^[i+1] (W h) := scaled_rates68 h (i+1)
    rw [vt83,← rate] at e
    convert e using 1
    rw [← mul_div_assoc]
    congr 1
    field_simp
    ring
  intro i hi lim
  by_cases mid : 17 ≤ i ∧ i ≤ 28
  · obtain ⟨lo,up⟩ := mid
    interval_cases i
    · exact hor 0 (by decide)
    · exact hor 1 (by decide)
    · exact hor 2 (by decide)
    · exact hor 3 (by decide)
    · exact hor 4 (by decide)
    · exact hor 5 (by decide)
    · have e := slots70 h r co st g hw hu 23 (by decide)
      change (k h)⁻¹^0 * beta83 h^0 * τ^0 * symbol55 h r 23 / σ^0 ∈ O
      change (k h)⁻¹^0 * η^0 * symbol55 h r 23 ∈ O at e
      simpa only [pow_zero,one_mul,div_one] using e
    · exact ver 1 (by decide)
    · exact ver 2 (by decide)
    · exact ver 3 (by decide)
    · exact ver 4 (by decide)
    · exact ver 5 (by decide)
  · have off : i ≠ 34 ∧ i ≠ 35 := by
      constructor
      · intro e;subst i;change 6 ≤ 5 at lim;omega
      · intro e;subst i;change 6 ≤ 5 at lim;omega
    have a0 : mark77 i = false := by
      simp only [mark77,Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]
      omega
    have b0 : tag84 i = 0 := by
      unfold tag84;rw [if_neg]
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      omega
    have c0 : speed70 i = 0 := by unfold speed70;split_ifs <;> omega
    have v0 : speed77 i = 0 := by rw [speed77,if_neg (by simp [a0]),c0]
    have g0 : band84 2 i = 0 := by rw [band84,v0,if_neg (by omega)]
    have e0 : exp86 i = 0 := by rw [exp86,if_neg (by omega),b0]
    have mem := slots70 h r co st g hw hu i hi
    rw [c0,pow_zero,mul_one] at mem
    rw [wt77,if_neg (by simp [a0]),e0,v0,g0,pow_zero,pow_zero,pow_zero,mul_one,mul_one,div_one]
    exact mem

end QSR.Integration.Ord.AxisField.Lower
