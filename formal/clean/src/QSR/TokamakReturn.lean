import QSR.RankNecessity
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Conservation of the magnetic one-form on true generator trajectories and
constancy of the section return time, on a finite local flow patch. -/

noncomputable section

namespace QSR.Target

open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank Matrix Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local data available from smooth dependence for the generator ODE. The section
and the time interval may be small. No return or symmetry is part of the patch. -/
structure GeneratorFlowPatch (Ω : Set V) (u : Field) (I : Set ℝ) (D : Set E)
    (F : ℝ × E → V) : Prop where
  timeOpen : IsOpen I
  timeConvex : Convex ℝ I
  zeroMem : 0 ∈ I
  labelsOpen : IsOpen D
  inside : ∀ z ∈ I ×ˢ D, F z ∈ Ω
  regular : ∀ z ∈ I ×ˢ D, ContDiffAt ℝ 2 F z
  velocity : ∀ z ∈ I ×ˢ D, fderiv ℝ F z (1,0) = u (F z)

private theorem constant_on_time {I : Set ℝ} {f : ℝ → ℝ} (cv : Convex ℝ I)
    (op : IsOpen I) (df : ∀ t ∈ I, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f s = f t := by
  apply cv.is_const_of_fderivWithin_eq_zero
    (fun z hz => (df z hz).differentiableAt.differentiableWithinAt) _ hs ht
  intro z hz
  rw [fderivWithin_of_isOpen op hz,(df z hz).hasFDerivAt.fderiv]
  ext
  simp

private theorem magnetic_one_form_derivative {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ Ω) (v : V) :
    B x ⬝ᵥ fderiv ℝ u x v + fderiv ℝ B x (u x) ⬝ᵥ v = 0 := by
  have preserve : PreservesAt B u x := by
    refine ⟨(smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp),
      (smoothAt_of_near hq.smoothU (subset_closure hx)).differentiableAt (by simp),
      sub_eq_zero.mp (interior_identities ho he hq hx).2.1, ?_⟩
    rw [show (fun z => B z ⬝ᵥ u z) = (fun z => u z ⬝ᵥ B z) by
      funext z; exact dotProduct_comm ..]
    exact hq.covectorEq x hx
  rw [(preservation_values preserve).1, neg_dotProduct, dotProduct_comm (_ *ᵥ _) v,
    dotProduct_mulVec, eval_fieldJet, dotProduct_comm, add_neg_cancel]

/-- On a C² patch of a genuine generator flow the two observed scalars and every
transverse component of the pulled-back magnetic covector are independent of time. -/
theorem strongQS_generator_flow_observations {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {I : Set ℝ} {D : Set E} {F : ℝ × E → V} (patch : GeneratorFlowPatch Ω u I D F)
    {t : ℝ} (ht : t ∈ I) {w : E} (hw : w ∈ D) :
    strength B (F (t,w)) = strength B (F (0,w)) ∧
    alongB B (F (t,w)) = alongB B (F (0,w)) ∧
    ∀ v : E, B (F (t,w)) ⬝ᵥ fderiv ℝ F (t,w) (0,v) =
      B (F (0,w)) ⬝ᵥ fderiv ℝ F (0,w) (0,v) := by
  let path := fun z : ℝ => F (z,w)
  have inΩ (s : ℝ) (hs : s ∈ I) := patch.inside (s,w) ⟨hs,hw⟩
  have sm (s : ℝ) (hs : s ∈ I) := patch.regular (s,w) ⟨hs,hw⟩
  have dpath (s : ℝ) (hs : s ∈ I) : HasDerivAt path (u (path s)) s := by
    rw [← patch.velocity (s,w) ⟨hs,hw⟩]
    exact ((sm s hs).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))
  have scalar (f : Scalar)
      (df : ∀ s ∈ I, DifferentiableAt ℝ f (path s))
      (inv : ∀ s ∈ I, fderiv ℝ f (path s) (u (path s)) = 0) :
      f (path t) = f (path 0) := by
    apply constant_on_time (f := f ∘ path) patch.timeConvex patch.timeOpen _ ht patch.zeroMem
    intro s hs
    rw [← inv s hs]
    exact (df s hs).hasFDerivAt.comp_hasDerivAt s (dpath s hs)
  have data s hs := data_smooth (B := B) (smoothAt_of_near he.smoothB (subset_closure (inΩ s hs)))
  have inv s hs := generator_invariants ho he hq (inΩ s hs)
  refine ⟨scalar _ (fun s hs => (data s hs).1.differentiableAt (by simp))
    (fun s hs => (inv s hs).1), scalar _ (fun s hs => (data s hs).2.1.differentiableAt (by simp))
    (fun s hs => (inv s hs).2.1), ?_⟩
  intro v
  let col := fun z : ℝ × E => fderiv ℝ F z (0,v)
  let e : ℝ × E := (1,0)
  apply constant_on_time (f := fun s => B (path s) ⬝ᵥ col (s,w)) patch.timeConvex
    patch.timeOpen _ ht patch.zeroMem
  intro s hs
  let z : ℝ × E := (s,w)
  have derF := (sm s hs).differentiableAt (by norm_num)
  have derD := ((sm s hs).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have evalDer (d : ℝ × E) := (ContinuousLinearMap.apply ℝ V d).hasFDerivAt.comp z derD.hasFDerivAt
  have eqv : (fun y => fderiv ℝ F y e) =ᶠ[𝓝 z] u ∘ F := by
    filter_upwards [(patch.timeOpen.prod patch.labelsOpen).mem_nhds (show z ∈ I ×ˢ D from ⟨hs,hw⟩)]
      with y hy using patch.velocity y hy
  have du := (smoothAt_of_near hq.smoothU (subset_closure (inΩ s hs))).differentiableAt (by simp)
  have mixed : fderiv ℝ (fderiv ℝ F) z e (0,v) = fderiv ℝ u (path s) (col z) := by
    have eqn := DFunLike.congr_fun (eqv.fderiv_eq (𝕜 := ℝ)) (0,v)
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ V e) ∘ fderiv ℝ F) z (0,v) = _ at eqn
    rw [(evalDer e).fderiv,(du.hasFDerivAt.comp z derF.hasFDerivAt).fderiv] at eqn
    rw [(sm s hs).isSymmSndFDerivAt (by norm_num) e (0,v)]
    exact eqn
  have dcol : HasDerivAt (fun t => col (t,w)) (fderiv ℝ u (path s) (col z)) s := by
    rw [← mixed]
    have darg : HasDerivAt (fun j : ℝ => (j,w)) (1,0) s := HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s w)
    exact (evalDer (0,v)).comp_hasDerivAt (f := fun j : ℝ => (j,w)) s darg
  have db := ((smoothAt_of_near he.smoothB (subset_closure (inΩ s hs))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt s (dpath s hs)
  have h := dotCLM.hasDerivAt_of_bilinear db dcol
  rw [← magnetic_one_form_derivative ho he hq (inΩ s hs) (col z)]
  exact h

/-- A differentiable candidate time at which the generator meets the initial
section anywhere must return each label to itself. Nonorthogonality on the section
then gives one return time on the entire convex patch of labels. -/
theorem strongQS_generator_return_time_constant {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {I : Set ℝ} {D : Set E} {F : ℝ × E → V} (patch : GeneratorFlowPatch Ω u I D F)
    (conv : Convex ℝ D) {T : E → ℝ} (smoothT : ∀ w ∈ D, DifferentiableAt ℝ T w)
    (time : ∀ w ∈ D, T w ∈ I)
    (hits : ∀ w ∈ D, ∃ w' ∈ D, F (T w,w) = F (0,w'))
    (coordinates : InjOn (fun w => (strength B (F (0,w)),alongB B (F (0,w)))) D)
    (nonorthogonal : ∀ w ∈ D, B (F (0,w)) ⬝ᵥ u (F (0,w)) ≠ 0) :
    (∀ w ∈ D, F (T w,w) = F (0,w)) ∧ ∀ w ∈ D, ∀ w' ∈ D, T w = T w' := by
  have endeq (w : E) (hw : w ∈ D) : F (T w,w) = F (0,w) := by
    obtain ⟨w',hw',hit⟩ := hits w hw
    have ob := strongQS_generator_flow_observations ho he hq patch (time w hw) hw
    rw [hit] at ob
    have same : w' = w := coordinates hw' hw (Prod.ext ob.1 ob.2.1)
    simpa only [same] using hit
  refine ⟨endeq,?_⟩
  have zeroDiff (w : E) (hw : w ∈ D) : fderiv ℝ T w = 0 := by
    let z := (T w,w)
    let z₀ := ((0:ℝ),w)
    have hs := patch.regular z ⟨time w hw,hw⟩
    have hs₀ := patch.regular z₀ ⟨patch.zeroMem,hw⟩
    have endpoint : (fun y => F (T y,y)) =ᶠ[𝓝 w] fun y => F (0,y) := by
      filter_upwards [patch.labelsOpen.mem_nhds hw] with y hy using endeq y hy
    have endDer := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp (f := fun y => (T y,y)) w
      ((smoothT w hw).hasFDerivAt.prodMk (hasFDerivAt_id w))
    have baseDer := (hs₀.differentiableAt (by norm_num)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right (0:ℝ) w)
    ext v
    have fv := DFunLike.congr_fun (endpoint.fderiv_eq (𝕜 := ℝ)) v
    change fderiv ℝ (F ∘ fun y => (T y,y)) w v = fderiv ℝ (F ∘ Prod.mk (0:ℝ)) w v at fv
    rw [endDer.fderiv,baseDer.fderiv] at fv
    change fderiv ℝ F z (fderiv ℝ T w v,v) = fderiv ℝ F z₀ (0,v) at fv
    have split : (fderiv ℝ T w v,v) =
        (fderiv ℝ T w v) • ((1,0) : ℝ × E) + (0,v) := by ext <;> simp
    rw [split,map_add,map_smul,patch.velocity z ⟨time w hw,hw⟩] at fv
    have push := congrArg (fun b => B (F z) ⬝ᵥ b) fv
    have ob := (strongQS_generator_flow_observations ho he hq patch (time w hw) hw).2.2 v
    change B (F z) ⬝ᵥ fderiv ℝ F z (0,v) = B (F z₀) ⬝ᵥ fderiv ℝ F z₀ (0,v) at ob
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,ob] at push
    have atBase : F z = F z₀ := endeq w hw
    rw [atBase] at push
    exact (mul_eq_zero.mp (add_eq_right.mp push)).resolve_right (nonorthogonal w hw)
  intro w hw w' hw'
  exact conv.is_const_of_fderivWithin_eq_zero (fun w hw => (smoothT w hw).differentiableWithinAt)
    (fun w hw => (fderivWithin_of_isOpen patch.labelsOpen hw).trans (zeroDiff w hw)) hw hw'

#print axioms strongQS_generator_flow_observations
#print axioms strongQS_generator_return_time_constant

end QSR.Target
