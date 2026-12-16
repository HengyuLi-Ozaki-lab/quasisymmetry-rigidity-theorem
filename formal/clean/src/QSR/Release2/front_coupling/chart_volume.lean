import QSR.Target
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! The angular seam is counted once. Actual physical volume is related to the
three iterated parameter integrals through the Jacobian of the embedding. -/
noncomputable section
namespace QSR.FrontVolume
open QSR.LocalJet QSR.Target MeasureTheory Set
open scoped Topology ENNReal
abbrev Labels := ℝ × (ℝ × ℝ)

def unpack : V ≃ᵐ Labels :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))

theorem unpack_volume : MeasurePreserving unpack := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

def parameterBox (L R Θ : Set ℝ) : Set V := unpack ⁻¹' (L ×ˢ (R ×ˢ Θ))
def pull (F : V→ℝ) (q : Labels) : ℝ := F (unpack.symm q)

theorem box_integral (L R Θ : Set ℝ) (F : V→ℝ)
    (joint : IntegrableOn (pull F) (L ×ˢ (R ×ˢ Θ)))
    (slice : ∀ l∈L, IntegrableOn (fun q : ℝ×ℝ => pull F (l,q)) (R ×ˢ Θ)) (ml : MeasurableSet L) :
    (∫ z in parameterBox L R Θ,F z)=∫ l in L,∫ r in R,∫ t in Θ,pull F (l,r,t) := by
  have eqn := unpack_volume.symm unpack |>.setIntegral_image_emb unpack.symm.measurableEmbedding F (L ×ˢ (R ×ˢ Θ))
  have sets : unpack.symm '' (L ×ˢ (R ×ˢ Θ))=parameterBox L R Θ := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; change unpack (unpack.symm y) ∈ L ×ˢ (R ×ˢ Θ); rwa [unpack.apply_symm_apply]
    · intro hx; exact ⟨unpack x,hx,unpack.symm_apply_apply x⟩
  rw [sets] at eqn
  rw [eqn]
  change (∫ q in L ×ˢ (R ×ˢ Θ),pull F q ∂(volume.prod volume))=_
  rw [setIntegral_prod _ joint]
  exact setIntegral_congr_fun ml fun l hl => setIntegral_prod _ (slice l hl)

/-- The two bounds permit dropping a nonconstant angular Jacobian without differentiating it. -/
theorem physical_volume_comparison {D : Set V} (md : MeasurableSet D) {X : V→V} {DX : V→V→L[ℝ] V}
    (diff : ∀ x∈D, HasFDerivWithinAt X (DX x) D x) (inj : InjOn X D)
    {m M : ℝ} (jac : ∀ x∈D, m≤|(DX x).det| ∧ |(DX x).det|≤M)
    (F : V→ℝ) (pos : ∀ x∈D, 0≤F (X x))
    (raw : IntegrableOn (F ∘ X) D) (physical : IntegrableOn F (X '' D)) :
    m*(∫ z in D,F (X z))≤(∫ x in X '' D,F x) ∧
      (∫ x in X '' D,F x)≤M*(∫ z in D,F (X z)) := by
  have gb := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume md diff inj F).mp physical
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md diff inj F]
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · exact setIntegral_mono_on (raw.const_mul _) gb md (fun z hz => mul_le_mul_of_nonneg_right (jac z hz).1 (pos z hz))
  · exact setIntegral_mono_on gb (raw.const_mul _) md (fun z hz => mul_le_mul_of_nonneg_right (jac z hz).2 (pos z hz))

structure CircleIntegrable (L R Θ : Set ℝ) (F : V→ℝ) : Prop where
  whole : IntegrableOn (pull F) (L ×ˢ (R ×ˢ Θ))
  slices : ∀ l∈L, IntegrableOn (fun q : ℝ×ℝ => pull F (l,q)) (R ×ˢ Θ)

/-- The inner comparison is over a whole angular period. Integrability, without
bounds on pointwise angular values, suffices for both outer integrations. -/
theorem unweighted_box_bound {L R Θ : Set ℝ} (ml : MeasurableSet L) (mr : MeasurableSet R)
    {F G : V→ℝ} (hf : CircleIntegrable L R Θ F) (hg : CircleIntegrable L R Θ G)
    {a : ℝ} (circle : ∀ l∈L, ∀ r∈R,
      (∫ t in Θ,pull F (l,r,t))≤a*(∫ t in Θ,pull G (l,r,t))) :
    (∫ z in parameterBox L R Θ,F z)≤a*(∫ z in parameterBox L R Θ,G z) := by
  let inner := fun (f : V→ℝ) (l : ℝ) => ∫ q in R ×ˢ Θ,pull f (l,q)
  have one {f : V→ℝ} (h : CircleIntegrable L R Θ f) (l : ℝ) (hl : l∈L) :
      Integrable (fun r => ∫ t in Θ,pull f (l,r,t)) (volume.restrict R) := by
    have a := h.slices l hl
    change Integrable _ ((volume.prod volume).restrict (R ×ˢ Θ)) at a
    rw [← Measure.prod_restrict] at a
    exact a.integral_prod_left
  have two {f : V→ℝ} (h : CircleIntegrable L R Θ f) : IntegrableOn (inner f) L := by
    have a := h.whole
    change Integrable _ ((volume.prod volume).restrict (L ×ˢ (R ×ˢ Θ))) at a
    rw [← Measure.prod_restrict] at a
    exact a.integral_prod_left
  have unpacked {f : V→ℝ} (h : CircleIntegrable L R Θ f) :
      (∫ z in parameterBox L R Θ,f z)=∫ l in L,inner f l := by
    rw [box_integral L R Θ f h.whole h.slices ml]
    exact setIntegral_congr_fun ml fun l hl => (setIntegral_prod _ (h.slices l hl)).symm
  rw [unpacked hf,unpacked hg,← integral_const_mul]
  apply setIntegral_mono_on (two hf) ((two hg).const_mul a) ml
  intro l hl
  change (∫ q in R ×ˢ Θ,pull F (l,q) ∂(volume.prod volume))≤a*(∫ q in R ×ˢ Θ,pull G (l,q) ∂(volume.prod volume))
  rw [setIntegral_prod _ (hf.slices l hl),setIntegral_prod _ (hg.slices l hl),← integral_const_mul]
  exact setIntegral_mono_on (one hf l hl) ((one hg l hl).const_mul _) mr (circle l hl)

/-- Complete θ-circle bounds in the genuine chart imply a physical volume
bound, with condition-number loss M/m from its actual Jacobian determinant. -/
theorem whole_circle_to_vessel {L R Θ : Set ℝ} (ml : MeasurableSet L) (mr : MeasurableSet R)
    (mt : MeasurableSet Θ) {X : V→V} {DX : V→V→L[ℝ] V}
    (diff : ∀ x∈parameterBox L R Θ, HasFDerivWithinAt X (DX x) (parameterBox L R Θ) x)
    (inj : InjOn X (parameterBox L R Θ)) {m M a : ℝ} (mp : 0<m) (Mn : 0≤M) (an : 0≤a)
    (jac : ∀ x∈parameterBox L R Θ, m≤|(DX x).det| ∧ |(DX x).det|≤M)
    {F G : V→ℝ} (pos : ∀ x∈parameterBox L R Θ, 0≤F (X x) ∧ 0≤G (X x))
    (rf : IntegrableOn (F ∘ X) (parameterBox L R Θ)) (rg : IntegrableOn (G ∘ X) (parameterBox L R Θ))
    (pf : IntegrableOn F (X '' parameterBox L R Θ)) (pg : IntegrableOn G (X '' parameterBox L R Θ))
    (hf : CircleIntegrable L R Θ (F ∘ X)) (hg : CircleIntegrable L R Θ (G ∘ X))
    (circle : ∀ l∈L, ∀ r∈R, (∫ t in Θ,pull (F ∘ X) (l,r,t))≤a*(∫ t in Θ,pull (G ∘ X) (l,r,t))) :
    (∫ x in X '' parameterBox L R Θ,F x)≤(M*a/m)*(∫ x in X '' parameterBox L R Θ,G x) := by
  have md : MeasurableSet (parameterBox L R Θ) := unpack.measurable (ml.prod (mr.prod mt))
  have left := (physical_volume_comparison md diff inj jac F (fun x h => (pos x h).1) rf pf).2
  have right := (physical_volume_comparison md diff inj jac G (fun x h => (pos x h).2) rg pg).1
  have plain := unweighted_box_bound ml mr hf hg circle
  have cap := left.trans (mul_le_mul_of_nonneg_left plain Mn)
  rw [div_mul_eq_mul_div,(le_div_iff₀ mp)]
  let Z := ∫ x in parameterBox L R Θ, G (X x)
  calc
    _ ≤ (M*(a*Z))*m := mul_le_mul_of_nonneg_right cap mp.le
    _ = (M*a)*(m*Z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left right (mul_nonneg Mn an)

#print axioms unweighted_box_bound
#print axioms whole_circle_to_vessel
#print axioms unpack_volume
#print axioms box_integral
#print axioms physical_volume_comparison
end QSR.FrontVolume
