import QSR.TokamakDivCurlLaplacian

/-! Trace the Hessian of the actual contraction s = 2 B·U. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.RotationVariation Matrix Filter Set
open scoped ContDiff Topology

private theorem pair_row {F G : Field} {x : V} (sf : DifferentiableAt ℝ F x)
    (sg : DifferentiableAt ℝ G x) (v : V) :
    fderiv ℝ (fun y => F y ⬝ᵥ G y) x v =
    F x ⬝ᵥ fderiv ℝ G x v + fderiv ℝ F x v ⬝ᵥ G x := by
  change fderiv ℝ (fun y => dotCLM (F y) (G y)) x v = _
  rw [dotCLM.fderiv_of_bilinear sf sg]
  rfl

private theorem directional_hasDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} {x : V} (hf : ContDiffAt ℝ 2 f x) (v : V) :
    HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
  (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt

private theorem pair_hessian {B U : Field} {x : V} (sb : ContDiffAt ℝ 2 B x)
    (su : ContDiffAt ℝ 2 U x) (v : V) :
    fderiv ℝ (fderiv ℝ (fun y => B y ⬝ᵥ U y)) x v v =
    B x ⬝ᵥ fderiv ℝ (fderiv ℝ U) x v v +
    fderiv ℝ (fderiv ℝ B) x v v ⬝ᵥ U x + 2 * (fderiv ℝ B x v ⬝ᵥ fderiv ℝ U x v) := by
  let db := fun y => fderiv ℝ B y v
  let du := fun y => fderiv ℝ U y v
  let f := fun y => B y ⬝ᵥ U y
  have bd := sb.differentiableAt one_le_two
  have ud := su.differentiableAt one_le_two
  have bs := directional_hasDeriv sb v
  have us := directional_hasDeriv su v
  have fs : ContDiffAt ℝ 2 f x := (dotCLM.contDiff.contDiffAt.comp x sb).clm_apply su
  have eqn : (fun y => fderiv ℝ f y v) =ᶠ[𝓝 x] fun y => B y ⬝ᵥ du y + db y ⬝ᵥ U y := by
    filter_upwards [sb.eventually (by norm_num),su.eventually (by norm_num)] with y hb hu
    exact pair_row (hb.differentiableAt one_le_two) (hu.differentiableAt one_le_two) v
  have d := DFunLike.congr_fun (eqn.fderiv_eq (𝕜 := ℝ)) v
  have l : DifferentiableAt ℝ (fun y => B y ⬝ᵥ du y) x :=
    (dotCLM.differentiableAt.comp x bd).clm_apply us.differentiableAt
  have r : DifferentiableAt ℝ (fun y => db y ⬝ᵥ U y) x :=
    (dotCLM.differentiableAt.comp x bs.differentiableAt).clm_apply ud
  rw [(directional_hasDeriv fs v).fderiv,fderiv_add l r] at d
  change fderiv ℝ (fderiv ℝ f) x v v = fderiv ℝ _ x v + fderiv ℝ _ x v at d
  rw [pair_row bd us.differentiableAt,pair_row bs.differentiableAt ud] at d
  rw [bs.fderiv,us.fderiv] at d
  convert d using 1
  dsimp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  ring

theorem tokamak_laplacian_pairing {B U : Field} {x : V} (sb : ContDiffAt ℝ 2 B x)
    (su : ContDiffAt ℝ 2 U x) :
    tokamakLaplacian (fun y => B y ⬝ᵥ U y) x =
      B x ⬝ᵥ tokamakLaplacian U x + tokamakLaplacian B x ⬝ᵥ U x +
        2 * ∑ i : Fin 3, (fderiv ℝ B x (basisVec i) ⬝ᵥ fderiv ℝ U x (basisVec i)) := by
  simp only [tokamakLaplacian,pair_hessian sb su,Fin.sum_univ_three,dotProduct_add,add_dotProduct]
  ring

/-- The scalar partner of the physical vector equation. The remaining terms
are explicitly the lower-order vector remainder, U and its first derivatives. -/
theorem tokamak_contracted_scalar_equation {Ω : Set V} {B U : Field} {p s : Scalar}
    {x : V} (he : Equilibrium Ω B p) (hy : x ∈ Ω) (su : ContDiffAt ℝ 2 U x)
    (hpair : s =ᶠ[𝓝 x] fun y => 2 * (B y ⬝ᵥ U y)) (α η : ℝ) (v m : V)
    (eqn : tokamakLaplacian U x =
      principalTerm (B x) (grad (totalPressure p B) x) v α η
        (QSR.FluxTransport.alongB B x) (QSR.FluxTransport.strength B x) + m) :
    tokamakLaplacian s x + 2 * α / QSR.FluxTransport.strength B x *
        (grad (totalPressure p B) x ⬝ᵥ v) =
      2 * (B x ⬝ᵥ m) + 2 * (tokamakLaplacian B x ⬝ᵥ U x) +
        4 * ∑ i : Fin 3, (fderiv ℝ B x (basisVec i) ⬝ᵥ fderiv ℝ U x (basisVec i)) := by
  let f := fun y => B y ⬝ᵥ U y
  have sb := (smoothAt_of_near he.smoothB (subset_closure hy)).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have sf : ContDiffAt ℝ 2 f x := (dotCLM.contDiff.contDiffAt.comp x sb).clm_apply su
  have eqadd : s =ᶠ[𝓝 x] fun y => f y + f y := by simpa only [two_mul] using hpair
  have ds : fderiv ℝ s =ᶠ[𝓝 x] fun y => fderiv ℝ f y + fderiv ℝ f y := by
    filter_upwards [eqadd.eventuallyEq_nhds,sf.eventually (by norm_num)] with y eqn sfy
    rw [eqn.fderiv_eq,fderiv_add (sfy.differentiableAt one_le_two) (sfy.differentiableAt one_le_two)]
  have df := (sf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have ds2 := ds.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_add df df] at ds2
  have scale : tokamakLaplacian s x = 2 * tokamakLaplacian f x := by
    simp only [tokamakLaplacian,ds2,ContinuousLinearMap.add_apply,Finset.sum_add_distrib,two_mul]
  rw [scale,tokamak_laplacian_pairing sb su,eqn,dotProduct_add,
    (principal_contraction he hy v α η).2]
  ring

#print axioms tokamak_contracted_scalar_equation
#print axioms tokamak_laplacian_pairing
end QSR.Target
