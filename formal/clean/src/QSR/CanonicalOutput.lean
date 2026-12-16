import QSR.AxisKilling

/-! Eliminate the output-generator existential for the actual Revision 4 target. -/
noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.FluxTransport Matrix Set Filter
open scoped ContDiff Topology

private theorem scaled_grad {f : Scalar} {x : V} (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    grad (fun y => c * f y) x = c • grad f x := by
  funext i
  simp [grad, fderiv_const_mul hf]

private theorem scaled_flux {Ω : Set V} {B : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hf : Flux Ω B p ψ) {c : ℝ} (hc : c ≠ 0) :
    Flux Ω B p (fun y => c * ψ y) := by
  have grd (x : V) (hx : x ∈ closure Ω) :=
    scaled_grad ((smoothAt_of_near hf.smoothFlux hx).differentiableAt (by simp)) c
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨U,ho,hi,hs⟩ := hf.smoothFlux
    exact ⟨U,ho,hi,contDiffOn_const.mul hs⟩
  · intro x hx
    simp only [grd x (subset_closure hx), dotProduct_smul, hf.fieldTangent x hx, smul_zero]
  · obtain ⟨d,hd⟩ := hf.boundaryConstant
    exact ⟨c*d, fun x hx => congrArg (fun r => c*r) (hd x hx)⟩
  · obtain ⟨γ,hγ,hin,crit,normal⟩ := hf.axis
    refine ⟨γ,hγ,hin,fun x hx => by simp [grd x hx, hc, crit x hx],?_⟩
    intro s
    let x := γ s
    have hm : x ∈ Ω := hin (mem_range_self s)
    have near : grad (fun y => c * ψ y) =ᶠ[𝓝 x] fun y => c • grad ψ y := by
      filter_upwards [hΩ.isOpen.mem_nhds hm] with y hy using grd y (subset_closure hy)
    have hsm := smoothAt_of_near hf.smoothFlux (subset_closure hm)
    have hg : DifferentiableAt ℝ (grad ψ) x := coordGradient.differentiableAt.comp x
      ((hsm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    have Hess := near.fderiv_eq.trans (fderiv_const_smul hg c)
    change NormalDefinite (fun y => c * ψ y) x (deriv γ s)
    unfold NormalDefinite
    simp only [Hess, ContinuousLinearMap.smul_apply, smul_dotProduct, smul_eq_mul]
    rcases normal s with pos|neg <;> rcases lt_or_gt_of_ne hc with hn|hp
    · exact Or.inr fun v hv hvn => mul_neg_of_neg_of_pos hn (pos v hv hvn)
    · exact Or.inl fun v hv hvn => mul_pos hp (pos v hv hvn)
    · exact Or.inl fun v hv hvn => mul_pos_of_neg_of_neg hn (neg v hv hvn)
    · exact Or.inr fun v hv hvn => mul_neg_of_pos_of_neg hp (neg v hv hvn)
  · obtain ⟨P,hP⟩ := hf.pressureProfile
    exact ⟨fun t => P (c⁻¹*t), fun x hx => by simpa [← mul_assoc,hc] using hP x hx⟩

/-- Constant changes of units for the flux and generator preserve every
original field, boundary and normal-definiteness condition. The new field may
use a different smooth ambient extension off the closed domain. -/
theorem strongQS_scale_on_closure {Ω : Set V} {B U W : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ U)
    {c : ℝ} (hc : c ≠ 0) (hw : SmoothNear (closure Ω) W)
    (same : ∀ x ∈ closure Ω, W x = c • U x) :
    StrongQS Ω B p (fun y => c * ψ y) W := by
  refine ⟨scaled_flux hΩ hQ.flux hc,hw,?_,?_,?_,?_⟩
  · obtain ⟨x,hx,hn⟩ := hQ.nontrivial
    exact ⟨x,hx,by rw [same x hx]; exact smul_ne_zero hc hn⟩
  · intro x hx
    have hu := (smoothAt_of_near hQ.smoothU (subset_closure hx)).differentiableAt (by simp)
    have he : W =ᶠ[𝓝 x] fun y => c • U y := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using same y (subset_closure hy)
    have derivEq := he.fderiv_eq.trans (fderiv_const_smul hu c)
    have jet : fieldJet W x = c • fieldJet U x := by ext i j; simp [fieldJet,derivEq]
    simp [jet,Matrix.trace_smul,hQ.divZero x hx]
  · intro x hx
    rw [same x (subset_closure hx),map_smul,hQ.crossEq x hx,scaled_grad]
    exact (smoothAt_of_near hQ.flux.smoothFlux (subset_closure hx)).differentiableAt (by simp)
  · intro x hx
    have he : (fun y => W y ⬝ᵥ B y) =ᶠ[𝓝 x] fun y => c*(U y ⬝ᵥ B y) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [same y (subset_closure hy),smul_dotProduct,smul_eq_mul]
    have dotdiff : DifferentiableAt ℝ (fun y => U y ⬝ᵥ B y) x :=
      ((dotCLM.contDiff.contDiffAt.comp x (smoothAt_of_near hQ.smoothU (subset_closure hx))).clm_apply
        (smoothAt_of_near hE.smoothB (subset_closure hx))).differentiableAt (by simp)
    have gradEq : grad (fun y => W y ⬝ᵥ B y) x = c • grad (fun y => U y ⬝ᵥ B y) x := by
      rw [← scaled_grad dotdiff c]
      funext i
      exact congrArg (fun A : V →L[ℝ] ℝ => A (basisVec i)) he.fderiv_eq
    rw [same x (subset_closure hx),map_smul,gradEq,←smul_add,hQ.covectorEq x hx,smul_zero]

private theorem canonical_smooth (B : Field) (x : V) : ContDiff ℝ ∞ (physicalAxisRotation B x) := by
  let a := (1/(B x ⬝ᵥ B x)) • (B x ×₃ fderiv ℝ B x (B x))
  exact contDiff_const.add ((crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const))

theorem canonical_killing (B : Field) (x : V) (Ω : Set V) : Killing Ω (physicalAxisRotation B x) := by
  let a := (1/(B x ⬝ᵥ B x)) • (B x ×₃ fderiv ℝ B x (B x))
  intro y _
  have hd : fderiv ℝ (physicalAxisRotation B x) y = crossCLM a := by
    have h := (crossCLM a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
    exact (h.const_add (B x)).fderiv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [strain, fieldJet, hd, crossCLM, cross_apply, basisVec]

/-- Under the exact input hypotheses, testing for an output can quantify over
only its flux. Its generator is a closed formula from the first jet of B at
any one marked input axis point. -/
theorem killing_output_iff_canonical_flux {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    (∃ χ v, StrongQS Ω B p χ v ∧ Killing Ω v) ↔
      ∃ χ, StrongQS Ω B p χ (physicalAxisRotation B x) := by
  constructor
  · rintro ⟨χ,v,output,hK⟩
    obtain ⟨c,cn,all⟩ := killing_output_reconstructed hΩ hE input output hK
    refine ⟨fun y => c⁻¹ * χ y, strongQS_scale_on_closure hΩ hE output (inv_ne_zero cn)
      ⟨univ,isOpen_univ,subset_univ _,(canonical_smooth B x).contDiffOn⟩ ?_⟩
    intro y hy
    simp [all x hx hz y hy, smul_smul,cn]
  · rintro ⟨χ,output⟩
    exact ⟨χ,physicalAxisRotation B x,output,canonical_killing B x Ω⟩

/-- Exact logical equivalence for the original proposition, including all
input witnesses and independently chosen fluxes in its conclusion. -/
theorem conjectureA_iff_canonical_flux : ConjectureA ↔
    ∀ (Ω : Set V) (B : Field) (p ψ : Scalar) (u : Field), Domain Ω → Equilibrium Ω B p →
      StrongQS Ω B p ψ u → ∀ x ∈ closure Ω, grad ψ x = 0 →
        ∃ χ, StrongQS Ω B p χ (physicalAxisRotation B x) := by
  constructor
  · intro rigidity Ω B p ψ u hΩ hE input x hx hz
    exact (killing_output_iff_canonical_flux hΩ hE input hx hz).mp
      (rigidity Ω B p hΩ hE ⟨ψ,u,input⟩)
  · intro test Ω B p hΩ hE witness
    obtain ⟨ψ,u,input⟩ := witness
    obtain ⟨γ,_,hin,critical,_⟩ := input.flux.axis
    have hx := subset_closure (hin (mem_range_self 0))
    have hz := (critical _ hx).mpr (mem_range_self 0)
    exact (killing_output_iff_canonical_flux hΩ hE input hx hz).mpr
      (test Ω B p ψ u hΩ hE input (γ 0) hx hz)

/-- A mismatch at one physical interior point excludes every candidate
output for that input and gives precisely the logical negation of A. -/
theorem canonical_bracket_refutes_ConjectureA {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    {x y : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) (hy : y ∈ Ω)
    (mismatch : fderiv ℝ B y (physicalAxisRotation B x y) ≠
      fderiv ℝ (physicalAxisRotation B x) y (B y)) : ¬ ConjectureA := by
  intro rigidity
  obtain ⟨χ,output⟩ := conjectureA_iff_canonical_flux.mp rigidity Ω B p ψ u hΩ hE input x hx hz
  exact mismatch (sub_eq_zero.mp (interior_identities hΩ hE output hy).2.1)

#print axioms conjectureA_iff_canonical_flux
#print axioms canonical_bracket_refutes_ConjectureA
#print axioms strongQS_scale_on_closure
#print axioms canonical_killing
#print axioms killing_output_iff_canonical_flux
end QSR.Target
