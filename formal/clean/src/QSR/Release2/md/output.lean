import QSR.CanonicalOutput
import QSR.TokamakFluxFront
import QSR.TokamakMeridionalObstruction

/-! The last link of M-d on the original closed domain. The flux derivative along
the generator extends to the wall by continuity from the interior. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation Set Filter Function Matrix
open scoped Topology ContDiff
open private constrained_deriv_zero from QSR.TokamakMeridionalObstruction

/-- The flux of every original strong-QS witness is regular on the outer
boundary. Its generator is tangent for *every* local boundary defining function. -/
theorem strongQS_boundary_regular_tangent {Ω : Set V} {B U : Field} {p χ : Scalar}
    (ho : Domain Ω) (out : StrongQS Ω B p χ U) {x : V} (hx : x∈frontier Ω) :
    grad χ x ≠ 0 ∧ ∀ ρ, DefinesBoundary Ω x ρ → fderiv ℝ ρ x (U x)=0 := by
  have cx : x∈closure Ω := hx.1
  obtain ⟨γ,_,embedded,crit,_⟩ := out.flux.axis
  have regular : grad χ x≠0 := fun h => hx.2 (by
    simpa only [ho.isOpen.interior_eq] using embedded ((crit _ cx).mp h))
  have inΩ : EqOn (fun q => fderiv ℝ χ q (U q)) (fun _ => 0) Ω := by
    intro q hq
    change fderiv ℝ χ q (U q)=0
    rw [←eval_grad,←out.crossEq q hq]
    exact dot_cross_self _ _
  have ct : ContinuousOn (fun q => fderiv ℝ χ q (U q)) (closure Ω) := by
    intro q hq
    have s := smoothAt_of_near out.flux.smoothFlux hq
    have f := (s.fderiv_right (m:=∞) (by simp)).clm_apply (smoothAt_of_near out.smoothU hq)
    exact f.continuousAt.continuousWithinAt
  have tang := inΩ.of_subset_closure ct continuousOn_const subset_closure Subset.rfl cx
  obtain ⟨_,b,_,endpoints⟩ := tokamak_flux_endpoints ho out.flux
  have wall : χ x=b := (endpoints x cx).2.1.mpr hx
  refine ⟨regular,?_⟩
  intro ρ defn
  obtain ⟨zero,_,O,op,inO,sm,side⟩ := defn
  apply constrained_deriv_zero (sm.contDiffAt (op.mem_nhds inO))
    (smoothAt_of_near out.flux.smoothFlux cx) regular tang
  change ∀ᶠ y in 𝓝[{y : V | χ y=χ x}] x, ρ x≤ρ y
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (op.mem_nhds inO)] with y same hy
  rw [zero]
  apply le_of_not_gt
  intro neg
  have inside := (side y hy).mpr neg
  have atWall : y∈frontier Ω := (endpoints y (subset_closure inside)).2.1.mp ((show χ y=χ x from same).trans wall)
  exact atWall.2 (by simpa only [ho.isOpen.interior_eq] using inside)

/-- An explicitly linear flux relabelling solves every Revision 4 output
field for the prescribed rotation, up to and including the outer wall. -/
theorem closed_rotation_linear_relabel_output {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) {v o : V}
    {c : ℝ} (cn : c≠0) (agree : ∀ x∈closure Ω, K v o x = c • u x) :
    ∃ F : ℝ → ℝ, (∀ s,F s=c*s) ∧ ContDiff ℝ ∞ F ∧ (StrictMono F ∨ StrictAnti F) ∧
      (∀ s, deriv F s = c ∧ deriv F s≠0) ∧ StrongQS Ω B p (F ∘ ψ) (K v o) ∧ Killing Ω (K v o) ∧
      ∀ x∈frontier Ω, grad (F ∘ ψ) x≠0 ∧ ∀ ρ, DefinesBoundary Ω x ρ → fderiv ℝ ρ x (K v o x)=0 := by
  let F := fun s : ℝ => c*s
  have sd (s : ℝ) : HasDerivAt F c s := by simpa [F] using (hasDerivAt_id s).const_mul c
  have mono : StrictMono F ∨ StrictAnti F := by
    rcases lt_or_gt_of_ne cn with neg|pos
    · exact Or.inr (fun _ _ h => mul_lt_mul_of_neg_left h neg)
    · exact Or.inl (fun _ _ h => mul_lt_mul_of_pos_left h pos)
  have sk : ContDiff ℝ ∞ (K v o) := (crossCLM v).contDiff.comp (contDiff_id.sub contDiff_const)
  have out : StrongQS Ω B p (F ∘ ψ) (K v o) := strongQS_scale_on_closure ho he hq cn
    ⟨univ,isOpen_univ,subset_univ _,sk.contDiffOn⟩ agree
  have dk (x : V) : fderiv ℝ (K v o) x=crossCLM v :=
    ((crossCLM v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).fderiv
  have kill : Killing Ω (K v o) := by
    intro x _; ext i j
    fin_cases i <;> fin_cases j <;> simp [strain,fieldJet,dk,crossCLM,cross_apply,basisVec]
  exact ⟨F,fun _ => rfl,contDiff_const.mul contDiff_id,mono,fun s => ⟨(sd s).deriv,(sd s).deriv.trans_ne cn⟩,
    out,kill,fun _ hx => strongQS_boundary_regular_tangent ho out hx⟩

/-- The same construction supplies the exact two existential witnesses in the
main target whenever the prescribed geometric rotation has the stated scaling. -/
theorem closed_rotation_has_killing_output {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) {v o : V}
    (proportional : ∃ c : ℝ, c≠0 ∧ ∀ x∈closure Ω, K v o x=c • u x) :
    ∃ (ψK : Scalar) (uK : Field), StrongQS Ω B p ψK uK ∧ Killing Ω uK := by
  obtain ⟨c,nz,agree⟩ := proportional
  obtain ⟨F,_,_,_,_,out,kill,_⟩ := closed_rotation_linear_relabel_output ho he hq nz agree
  exact ⟨F ∘ ψ,K v o,out,kill⟩

#print axioms strongQS_boundary_regular_tangent
#print axioms closed_rotation_linear_relabel_output
#print axioms closed_rotation_has_killing_output
end QSR.Target
