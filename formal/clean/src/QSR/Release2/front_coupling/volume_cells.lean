import QSR.Release2.front_coupling.chart_volume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace QSR.FrontVolume
open QSR.LocalJet QSR.Target MeasureTheory Set

theorem pack_coordinates (q : Labels) : unpack.symm q = ![q.1,q.2.1,q.2.2] := by
  apply unpack.injective
  rw [unpack.apply_symm_apply]
  rfl

private theorem pack_continuous : Continuous (fun q : Labels => unpack.symm q) := by
  simp_rw [pack_coordinates]
  apply continuous_pi; intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

theorem continuous_circle_integrable {F : V→ℝ} (cf : Continuous F) (a b c d T : ℝ) :
    CircleIntegrable (Icc a b) (Icc c d) (Ioc 0 T) F := by
  have h : Continuous (pull F) := cf.comp pack_continuous
  have ins : Icc c d ×ˢ Ioc 0 T ⊆ Icc c d ×ˢ Icc 0 T := prod_mono Subset.rfl Ioc_subset_Icc_self
  refine ⟨(h.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (prod_mono Subset.rfl ins),fun l _ => ?_⟩
  exact ((h.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set ins

private theorem raw_integrable {F : V→ℝ} (cf : Continuous F) (a b c d T : ℝ) :
    IntegrableOn F (parameterBox (Icc a b) (Icc c d) (Ioc 0 T)) := by
  let C := Icc a b ×ˢ (Icc c d ×ˢ Icc 0 T)
  have hk : IsCompact (unpack.symm '' C) := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image pack_continuous
  apply (cf.continuousOn.integrableOn_compact hk).mono_set
  intro z hz
  exact ⟨unpack z,⟨hz.1,hz.2.1,Ioc_subset_Icc_self hz.2.2⟩,unpack.symm_apply_apply z⟩

private theorem physical_integrable {F : V→ℝ} {X : V→V} (cf : Continuous F) (cx : Continuous X)
    (a b c d T : ℝ) : IntegrableOn F (X '' parameterBox (Icc a b) (Icc c d) (Ioc 0 T)) := by
  let C := Icc a b ×ˢ (Icc c d ×ˢ Icc 0 T)
  have hk : IsCompact (X '' (unpack.symm '' C)) :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image pack_continuous).image cx
  apply (cf.continuousOn.integrableOn_compact hk).mono_set
  apply image_mono; intro z hz
  exact ⟨unpack z,⟨hz.1,hz.2.1,Ioc_subset_Icc_self hz.2.2⟩,unpack.symm_apply_apply z⟩

private theorem strip_bound {L R Θ : Set ℝ} (ml : MeasurableSet L) {F G : V→ℝ}
    (hf : CircleIntegrable L R Θ F) (hg : CircleIntegrable L R Θ G) {A : ℝ}
    (rows : ∀ l∈L, (∫ r in R,∫ t in Θ,pull F (l,r,t))≤A*(∫ r in R,∫ t in Θ,pull G (l,r,t))) :
    (∫ z in parameterBox L R Θ,F z)≤A*(∫ z in parameterBox L R Θ,G z) := by
  let inner := fun (f : V→ℝ) (l : ℝ) => ∫ q in R ×ˢ Θ,pull f (l,q)
  have one {f : V→ℝ} (h : CircleIntegrable L R Θ f) : IntegrableOn (inner f) L := by
    have a := h.whole
    change Integrable _ ((volume.prod volume).restrict (L ×ˢ (R ×ˢ Θ))) at a
    rw [← Measure.prod_restrict] at a
    exact a.integral_prod_left
  have sum {f : V→ℝ} (h : CircleIntegrable L R Θ f) :
      (∫ z in parameterBox L R Θ,f z)=∫ l in L,inner f l := by
    rw [box_integral L R Θ f h.whole h.slices ml]
    exact setIntegral_congr_fun ml fun l hl => (setIntegral_prod _ (h.slices l hl)).symm
  rw [sum hf,sum hg,←integral_const_mul]
  apply setIntegral_mono_on (one hf) ((one hg).const_mul A) ml
  intro l hl
  change (∫ q in R ×ˢ Θ,pull F (l,q) ∂(volume.prod volume))≤A*(∫ q in R ×ˢ Θ,pull G (l,q) ∂(volume.prod volume))
  rw [setIntegral_prod _ (hf.slices l hl),setIntegral_prod _ (hg.slices l hl)]
  exact rows l hl

/-- The input is exactly a radial/whole-angle comparison at each second label.
The test, map and both energies are genuine continuous functions; all integrability
is obtained on the compact closure. We integrate over a half-open angular seam. -/
theorem radial_circle_to_vessel {l₀ l₁ r₀ r₁ T : ℝ} (tp : 0≤T)
    {X : V→V} (cx : Continuous X) {DX : V→V→L[ℝ] V}
    (diff : ∀ x∈parameterBox (Icc l₀ l₁) (Icc r₀ r₁) (Ioc 0 T), HasFDerivAt X (DX x) x)
    (inj : InjOn X (parameterBox (Icc l₀ l₁) (Icc r₀ r₁) (Ioc 0 T)))
    {m M A : ℝ} (mp : 0<m) (Mn : 0≤M) (an : 0≤A)
    (jac : ∀ x∈parameterBox (Icc l₀ l₁) (Icc r₀ r₁) (Ioc 0 T), m≤|(DX x).det| ∧ |(DX x).det|≤M)
    {F G : V→ℝ} (cf : Continuous F) (cg : Continuous G) (pos : ∀ x, 0≤F x ∧ 0≤G x)
    (strips : ∀ l∈Icc l₀ l₁,
      (∫ r in Icc r₀ r₁, ∫ t in (0:ℝ)..T,pull (F ∘ X) (l,r,t))≤
      A*(∫ r in Icc r₀ r₁, ∫ t in (0:ℝ)..T,pull (G ∘ X) (l,r,t))) :
    let D := parameterBox (Icc l₀ l₁) (Icc r₀ r₁) (Ioc 0 T)
    (∫ x in X '' D,F x)≤(M*A/m)*(∫ x in X '' D,G x) := by
  intro D
  have md : MeasurableSet D := unpack.measurable (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ioc))
  have fd (x : V) (hx : x∈D) : HasFDerivWithinAt X (DX x) D x := (diff x hx).hasFDerivWithinAt
  have left := (physical_volume_comparison md fd inj jac F (fun x _ => (pos (X x)).1)
    (raw_integrable (cf.comp cx) ..) (physical_integrable cf cx ..)).2
  have right := (physical_volume_comparison md fd inj jac G (fun x _ => (pos (X x)).2)
    (raw_integrable (cg.comp cx) ..) (physical_integrable cg cx ..)).1
  simp only [intervalIntegral.integral_of_le tp] at strips
  have mid := strip_bound measurableSet_Icc (continuous_circle_integrable (cf.comp cx) ..)
    (continuous_circle_integrable (cg.comp cx) ..) strips
  have cap := left.trans (mul_le_mul_of_nonneg_left mid Mn)
  let Z := ∫ x in D,G (X x)
  rw [div_mul_eq_mul_div,le_div_iff₀ mp]
  calc
    _≤(M*(A*Z))*m := mul_le_mul_of_nonneg_right cap mp.le
    _=(M*A)*(m*Z) := by ring
    _≤_ := mul_le_mul_of_nonneg_left right (mul_nonneg Mn an)

#print axioms continuous_circle_integrable
#print axioms radial_circle_to_vessel
end QSR.FrontVolume
