import Centre89
import Model90
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K}

noncomputable def Y90 := beta83 h * S74 h
noncomputable def nu90 := yJet89 h 1 + 2*Y90 h
noncomputable def C90 := (nu90 h)^2 - (1+(Y90 h)^2)/2

noncomputable def errors90 : Fin 13 → K :=
  ![xJet89 h 1 - cd90 (Y90 h) (nu90 h),
    xJet89 h 2 - cf90 (Y90 h) (nu90 h),
    xJet89 h 3 - cz90 (Y90 h) (nu90 h),
    xJet89 h 4 - cM90 (Y90 h) (nu90 h),
    xJet89 h 5 - cL90 (Y90 h) (nu90 h),
    xJet89 h 6 - cU90 (Y90 h) (nu90 h),
    yJet89 h 2 - cq90 (Y90 h) (nu90 h),
    yJet89 h 3 - cr90 (Y90 h) (nu90 h),
    yJet89 h 4 - cN90 (Y90 h) (nu90 h),
    yJet89 h 5 - cT90 (Y90 h) (nu90 h),
    yJet89 h 6 - cV90 (Y90 h) (nu90 h),
    C90 h,eps83 h]

include r in
theorem vertical90 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (sb : Reduces O (beta83 h) 0) :
    Reduces O (Y90 h) 0 := by
  have sl := slots70 h r co st g hw hu 23 (by decide)
  change (k h)⁻¹^0 * η^0 * δ^[1] (Third.j h) ∈ O at sl
  rw [pow_zero,pow_zero,one_mul,one_mul] at sl
  have dw : δ (W h) ∈ O := by
    change δ^[1] (W h) ∈ O
    rw [← scaled_rates68 h 1]
    exact O.toSubring.mul_mem (co _) sl
  have q : q68 h ∈ O := O.toSubring.mul_mem (co _) (co _)
  have sm : S74 h ∈ O := O.toSubring.add_mem (O.toSubring.add_mem q (O.pow_mem hw 2)) dw
  have e := sb.mul (Reduces.self (⟨_,sm⟩ : O))
  rw [zero_mul] at e
  exact e

theorem error_zero90 (co : ConstantsIn O) (hy : Reduces O (Y90 h) 0)
    (se : Reduces O (eps83 h) 0) (centre : Centre89 h O) :
    ∃ p : ResidueField O, 2*p^2=1 ∧ Reduces O (nu90 h) p ∧
      ∀ i, Reduces O (errors90 h i) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨p,hp,hd,hf,hz,hM,hL,hU,hp₁,hq,hr,hN,hT,hV⟩ := centre
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have nu := hp₁.add (two.mul hy)
  rw [mul_zero,add_zero] at nu
  change Reduces O (nu90 h) p at nu
  have diff {x y : K} {u : ResidueField O} (a : Reduces O x u) (b : Reduces O y u) :
      Reduces O (x-y) 0 := by
    have e := a.sub b
    rwa [sub_self] at e
  refine ⟨p,hp,nu,?_⟩
  intro i
  fin_cases i
  · exact diff hd (cd_red90 hy nu)
  · exact diff hf (cf_red90 hy nu)
  · exact diff hz (cz_red90 hy nu)
  · exact diff hM (cM_red90 hy nu)
  · exact diff hL (cL_red90 hy nu)
  · exact diff hU (cU_red90 hy nu)
  · exact diff hq (cq_red90 hy nu)
  · exact diff hr (cr_red90 hy nu)
  · exact diff hN (cN_red90 hy nu)
  · exact diff hT (cT_red90 hy nu)
  · exact diff hV (cV_red90 hy nu)
  · have e := (nu.pow 2).sub (((Reduces.one O).add (hy.pow 2)).div two (by norm_num))
    rw [show p^2 - (1+(0:ResidueField O)^2)/2 = 0 by linear_combination hp/2] at e
    exact e
  · exact se

theorem normalize90 (co : ConstantsIn O) (hy : Reduces O (Y90 h) 0)
    (se : Reduces O (eps83 h) 0) (en : eps83 h ≠ 0) (centre : Centre89 h O) :
    ∃ (p : ResidueField O) (σ : K) (y : Fin 13 → ResidueField O),
      2*p^2=1 ∧ Reduces O (nu90 h) p ∧ Direction90 O (errors90 h) σ y := by
  obtain ⟨p,hp,nu,vanish⟩ := error_zero90 h co hy se centre
  obtain ⟨σ,y,d⟩ := direction90 (x:=errors90 h) en vanish
  exact ⟨p,σ,y,hp,nu,d⟩

end QSR.Integration.Ord.AxisField.Lower
