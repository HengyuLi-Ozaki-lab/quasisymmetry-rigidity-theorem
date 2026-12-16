import ReflectW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

private theorem strictW1d {a b : ℝ} (hab : 0 < a*b)
    (p q z j : ℝ) (np : (p:ℂ) ≠ 0) :
    (a:ℂ)^2 * (2*(j:ℂ)*(p:ℂ)+(z:ℂ)*(q:ℂ))^2 + 4*(a:ℂ)*(b:ℂ)*(p:ℂ)^2 ≠ 0 := by
  have h : p ≠ 0 := Complex.ofReal_ne_zero.mp np
  have t : 0 < a^2*(2*j*p+z*q)^2+4*a*b*p^2 := by
    rw [show 4*a*b=4*(a*b) by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos (mul_pos (by norm_num) hab) (sq_pos_of_ne_zero h))
  exact_mod_cast t.ne'

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

theorem posW1d (dk : δ (k h) ≠ 0) :
    let a := realInclusion m.a
    let b := realInclusion m.b
    a^2*(2*k h^2*j h + k h^3*(δ (j h)/δ (k h)))^2+4*a*b*k h^4 ≠ 0 := by
  intro a b
  have e : a^2 * (2*j h*δ (k h)+k h*δ (j h))^2+4*a*b*δ (k h)^2 ≠ 0 := by
    let pa := algebraMap ℂ R (m.a:ℂ)
    let pb := algebraMap ℂ R (m.b:ℂ)
    have ca : inc pa=a := inc.commutes _
    have cb : inc pb=b := inc.commutes _
    rw [← ca,← cb]
    change inc pa^2*(2*inc (AxisField.shear h)*δ (inc (curvature h))+
      inc (curvature h)*δ (inc (AxisField.shear h)))^2+4*inc pa*inc pb*δ (inc (curvature h))^2 ≠ 0
    simp only [δ_inc,← map_pow inc,← map_ofNat inc 2,← map_ofNat inc 4,← map_mul inc,← map_add inc]
    apply inc_ne
    have n : D (curvature h) ≠ 0 := by
      intro bad
      apply dk
      change δ (inc (curvature h)) = 0
      rw [δ_inc,bad,map_zero]
    obtain ⟨s,_,ns⟩ := arc_ne n isOpen_univ Set.univ_nonempty
    intro eq
    have v := congrArg (AxisField.value s) eq
    simp only [pa,pb,map_add,map_mul,map_pow,map_ofNat,map_zero,curvature,AxisField.shear,
      deriv_lift,AlgHom.commutes] at v
    unfold curvature at ns
    rw [deriv_lift] at ns
    exact strictW1d m.laws.elliptic (deriv (Pivot.k m) s) (deriv (S m) s) (Pivot.k m s) (S m s) ns v
  intro eq
  apply e
  apply mul_left_cancel₀ (pow_ne_zero 4 (show k h ≠ 0 from inc_ne (curvature_nonzero h)))
  field_simp at eq
  linear_combination eq

theorem nNonW1d (dk : δ (k h) ≠ 0)
    (inc : ∀ z ∈ Positions h, z ∈ O) (cur : CurveFastW1b h) (co : ConstantsIn O)
    {κ σ u₁ : ResidueField O}
    (rk : Reduces O (k h) κ) (rj : Reduces O (j h) σ)
    (ru : Reduces O (k h^3*(δ (j h)/δ (k h))) u₁) :
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    a^2*(2*κ^2*σ+u₁)^2+4*a*b*κ^4 ≠ 0 := by
  intro a b
  have ra : Reduces O (realInclusion m.a) a := co.specialize _
  have rb : Reduces O (realInclusion m.b) b := co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have v := ((ra.pow 2).mul (((two.mul (rk.pow 2)).mul rj).add ru |>.pow 2)).add
    (((four.mul ra).mul rb).mul (rk.pow 4))
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  have ma : realInclusion m.a ∈ Positions h := (Positions h).algebraMap_mem (m.a:ℂ)
  have mb : realInclusion m.b ∈ Positions h := (Positions h).algebraMap_mem (m.b:ℂ)
  have mu := mul_mem (pow_mem mk 3) (cur.1 _ mj)
  have mem := add_mem (mul_mem (pow_mem ma 2) (pow_mem
    (add_mem (mul_mem (mul_mem (natCast_mem (Positions h) 2) (pow_mem mk 2)) mj) mu) 2))
    (mul_mem (mul_mem (mul_mem (natCast_mem (Positions h) 4) ma) mb) (pow_mem mk 4))
  obtain ⟨w,nw,pw⟩ := base_unit67 inc ⟨_,mem⟩ (fun t => (posW1d h dk) (congrArg Subtype.val t))
  exact (pw.unique v) ▸ nw

end QSR.Integration.Ord.AxisField.Lower
