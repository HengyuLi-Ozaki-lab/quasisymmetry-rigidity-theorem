import Scale69
import CheckP70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem mult_jet70 (g : Tangent69 h O η) {z t : K} (mem : z ∈ intrinsic h)
    (hu : t*z ∈ O) (n : ℕ) : t*η^n*δ^[n] z ∈ O := by
  by_cases nz : z = 0
  · have zero : δ^[n] (0:K) = 0 := Function.iterate_fixed (map_zero δ) n
    rw [nz,zero,mul_zero]; exact O.zero_mem
  have q := O.toSubring.mul_mem hu (g.jets _ mem n)
  rwa [mul_assoc t z, mul_div_cancel₀ _ nz,← mul_assoc] at q

theorem error70 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (n : ℕ) : Reduces O (η^n * δ^[n] (error68 h)) 0 := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have hw : W h ∈ intrinsic h := l (first_coords h).2.1
  have hu : U h ∈ intrinsic h := l (first_coords h).2.2.1
  have q : q68 h ∈ intrinsic h :=
    mul_mem ((intrinsic h).algebraMap_mem _) ((intrinsic h).algebraMap_mem _)
  have e : error68 h ∈ intrinsic h := add_mem
    (add_mem (add_mem (intrinsic_stable h _ hw) (pow_mem hw 2)) q)
    (mul_mem (natCast_mem (intrinsic h) 2) hu)
  have sm : Reduces O (error68 h) 0 := by
    let a := algebraMap ℂ K (m.a:ℂ)
    let z := algebraMap ℂ K (m.lam:ℂ)
    have eq : error68 h = a*z/k h^2 - a^2/k h^4 := by
      unfold error68 q68
      linear_combination shear_law h
    rw [eq]
    have ra := co.specialize (m.a:ℂ)
    have rz := co.specialize (m.lam:ℂ)
    have p := (ra.mul rz).mul (st.pow 2)
    have s := (ra.pow 2).mul (st.pow 4)
    simpa only [a,z,inv_pow,← div_eq_mul_inv,zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 4 ≠ 0),mul_zero,sub_zero] using p.sub s
  by_cases ne : error68 h = 0
  · rw [ne,Function.iterate_fixed (map_zero δ),mul_zero]
    exact Reduces.zero O
  have t := (Reduces.self (⟨_,g.jets _ e n⟩ : O)).mul sm
  dsimp only at t
  rwa [div_mul_cancel₀ _ ne,mul_zero] at t

theorem slots70 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O) :
    ∀ i : ℕ, i < 36 → (k h)⁻¹ ^ wt68 i * η ^ speed70 i * symbol55 h r i ∈ O := by
  have kjet (n : ℕ) : (k h)⁻¹ ^ 1 * η^n * δ^[n] (k h) ∈ O := by
    rw [pow_one]
    exact mult_jet70 h g (seeds δ _ _ 0).1 (by
      change (k h)⁻¹ * k h ∈ O; rw [inv_mul_cancel₀ (show k h ≠ 0 from inc_ne (curvature_nonzero h))];exact O.one_mem) n
  have ia : (algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact co _
  have ok {z : K} (u : algebraMap ℂ K (m.a:ℂ)*z ∈ O) : z ∈ O := by
    have ne := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    have t := O.toSubring.mul_mem ia u
    rwa [← mul_assoc,inv_mul_cancel₀ ne,one_mul] at t
  have j0 : (k h)⁻¹ ^ 0 * η^0 * j h ∈ O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]
    apply ok; rwa [← shear h]
  have dj : δ (j h) ∈ O := by
    apply ok
    change algebraMap ℂ K (m.a:ℂ) * δ^[1] (j h) ∈ O
    rw [scaled_rates68]
    have q : q68 h ∈ O := O.toSubring.mul_mem (co _) (co _)
    have e := as_member (error70 h co st g 0)
    rw [pow_zero,one_mul,Function.iterate_zero_apply,error68] at e
    have two : (2:K) ∈ O := natCast_mem O.toSubring 2
    have m1 := O.toSubring.sub_mem (O.toSubring.sub_mem
      (O.toSubring.sub_mem e (O.toSubring.mul_mem two hu)) q) (O.pow_mem hw 2)
    rwa [add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at m1
  have jjet (n : ℕ) : (k h)⁻¹ ^ 0 * η^n * δ^[n+1] (j h) ∈ O := by
    rw [Function.iterate_succ_apply]
    exact mult_jet70 h g (seeds δ _ _ 1).2 (by rw [pow_zero,one_mul];exact dj) n
  have re (z : ℝ) : (k h)⁻¹ ^ 0 * η^0 * realInclusion z ∈ O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact co _
  intro i hi
  interval_cases i
  · exact kjet 0
  · exact j0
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
  · exact jjet 0
  · exact jjet 1
  · exact jjet 2
  · exact jjet 3
  · exact jjet 4
  · exact jjet 5
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kjet 7
  · exact jjet 6



end QSR.Integration.Ord.AxisField.Lower
