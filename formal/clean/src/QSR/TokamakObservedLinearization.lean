import QSR.GermFlux
import QSR.TokamakFlowTube
import QSR.TokamakTaylorRows
import QSR.TokamakNormalMatrix

/-! The label coordinates (|B|² − H, B(|B|²)) give a canonical linear
transverse magnetic velocity on every regular magnetic-axis slice. -/
noncomputable section
namespace QSR.TokamakTaylor
open QSR.Target QSR.LocalJet QSR.FluxTransport QSR.VacuumRank QSR.GermFlux
open QSR.CircleElimination Matrix Set Filter Metric
open scoped Topology ContDiff Matrix

def magneticLabels (B : Field) (H : ℝ) (x : V) : Plane := (strength B x-H,alongB B x)

def observedVelocity (B : Field) (x : V) : Plane := (alongB B x,secondAlong B x)

def labelOscillator (η : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (η • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem magneticLabels_velocity {B : Field} {x : V} (hB : ContDiffAt ℝ ∞ B x) (H : ℝ) :
    fderiv ℝ (magneticLabels B H) x (B x) = observedVelocity B x := by
  obtain ⟨hh,hg,_⟩ := data_smooth hB
  have d := (((hh.differentiableAt (by simp)).hasFDerivAt.sub_const H).prodMk
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact DFunLike.congr_fun d (B x)

/-- One negative restoring constant for the entire original input. The map F
is any fixed-phase transverse slice carrying the physical labels locally. -/
theorem magnetic_label_velocity_linearization {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ η : ℝ, η < 0 ∧ ∀ (F : Plane → V) (H : ℝ),
      F 0 ∈ Ω → grad ψ (F 0) = 0 → DifferentiableAt ℝ F 0 →
      (magneticLabels B H ∘ F =ᶠ[𝓝 0] id) →
      observedVelocity B (F 0) = 0 ∧
      HasFDerivAt (observedVelocity B ∘ F) (labelOscillator η) 0 := by
  obtain ⟨η,neg,frequency⟩ := axis_uniform_frequency ho he hq
  refine ⟨η,neg,?_⟩
  intro F H hx crit hF labels
  obtain ⟨g0,w0,_⟩ := axis_observations ho he hq hx crit
  refine ⟨Prod.ext g0 w0,?_⟩
  have data := data_smooth (smoothAt_of_near he.smoothB (subset_closure hx))
  have ds := ((data.1.differentiableAt (by simp)).hasFDerivAt.sub_const H).comp 0 hF.hasFDerivAt
  have dg := (data.2.1.differentiableAt (by simp)).hasFDerivAt.comp 0 hF.hasFDerivAt
  have dw := (data.2.2.1.differentiableAt (by simp)).hasFDerivAt.comp 0 hF.hasFDerivAt
  have a : (fderiv ℝ (strength B) (F 0)).comp (fderiv ℝ F 0) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (ds.congr_of_eventuallyEq (labels.mono (fun x e => congrArg Prod.fst e.symm))).unique hasFDerivAt_fst
  have b : (fderiv ℝ (alongB B) (F 0)).comp (fderiv ℝ F 0) = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (dg.congr_of_eventuallyEq (labels.mono (fun x e => congrArg Prod.snd e.symm))).unique hasFDerivAt_snd
  rw [frequency _ (subset_closure hx) crit, ContinuousLinearMap.smul_comp, a] at dw
  rw [b] at dg
  exact dg.prodMk dw

/-- Coordinate matrix in the physical ordered (X,Z) plane. -/
def planeMatrix (d : Plane →L[ℝ] Plane) : M :=
  !![(d (1,0)).1,(d (0,1)).1; (d (1,0)).2,(d (0,1)).2]

theorem planeMatrix_apply (d : Plane →L[ℝ] Plane) (v : Plane) :
    d v = (linR (planeMatrix d) v, linZ (planeMatrix d) v) := by
  have dec : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by ext <;> simp
  rw [show d v = _ from congrArg d dec,map_add,map_smul,map_smul]
  ext <;> simp [linR,linZ,planeMatrix] <;> ring

private theorem planeMatrix_comp (d e : Plane →L[ℝ] Plane) :
    planeMatrix (d.comp e) = planeMatrix d * planeMatrix e := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | rw [planeMatrix_apply d (e (1,0))] | rw [planeMatrix_apply d (e (0,1))]
  all_goals simp [linR,linZ,planeMatrix]

private theorem planeMatrix_id : planeMatrix (ContinuousLinearMap.id ℝ Plane) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem planeMatrix_equiv (C : Plane ≃L[ℝ] Plane) :
    (planeMatrix C.toContinuousLinearMap).det ≠ 0 ∧
    planeMatrix C.symm.toContinuousLinearMap = (planeMatrix C.toContinuousLinearMap)⁻¹ := by
  have ident : C.toContinuousLinearMap.comp C.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Plane := by
    exact ContinuousLinearMap.ext (fun v => C.apply_symm_apply v)
  have prod := (planeMatrix_comp C.toContinuousLinearMap C.symm.toContinuousLinearMap).symm.trans
    ((congrArg planeMatrix ident).trans planeMatrix_id)
  exact ⟨det_ne_zero_of_right_inverse prod,(inv_eq_right_inv prod).symm⟩

theorem labelOscillator_matrix (η : ℝ) :
    planeMatrix (labelOscillator η) = !![0,1;η,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeMatrix,labelOscillator]

/-- A smooth label reparameterization X and its local inverse Y. On applying
the chain rule the derivative of DX is multiplied by the zero physical velocity
at the axis. Thus the new linearization depends only on DX(0). -/
theorem reparametrized_velocity_linearization {W X Y : Plane → Plane}
    {A : Plane →L[ℝ] Plane} {C : Plane ≃L[ℝ] Plane} (W0 : W 0 = 0)
    (dW : HasFDerivAt W A 0) (sX : ContDiffAt ℝ 2 X 0)
    (dX : HasFDerivAt X C.toContinuousLinearMap 0) (Y0 : Y (X 0) = 0)
    (dy : DifferentiableAt ℝ Y (X 0)) (inv : X ∘ Y =ᶠ[𝓝 (X 0)] id) :
    let Wnew := fun q => fderiv ℝ X (Y q) (W (Y q))
    Wnew (X 0) = 0 ∧
    HasFDerivAt Wnew ((C.toContinuousLinearMap.comp A).comp C.symm.toContinuousLinearMap) (X 0) ∧
    planeMatrix (fderiv ℝ Wnew (X 0)) =
      planeMatrix C.toContinuousLinearMap * planeMatrix A * (planeMatrix C.toContinuousLinearMap)⁻¹ := by
  have cx : HasFDerivAt X C.toContinuousLinearMap (Y (X 0)) := by rw [Y0]; exact dX
  have invD := ((cx.comp (X 0) dy.hasFDerivAt).congr_of_eventuallyEq inv.symm).unique (hasFDerivAt_id _)
  have iy : fderiv ℝ Y (X 0) = C.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    apply C.injective
    exact (DFunLike.congr_fun invD v).trans (C.apply_symm_apply v).symm
  have deriv := (sX.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have h := deriv.hasFDerivAt.clm_apply dW
  have e : HasFDerivAt (fun w => fderiv ℝ X w (W w)) (C.toContinuousLinearMap.comp A) 0 := by
    simpa only [W0,map_zero,add_zero,dX.fderiv] using h
  have ee : HasFDerivAt (fun w => fderiv ℝ X w (W w)) (C.toContinuousLinearMap.comp A) (Y (X 0)) := by rw [Y0]; exact e
  have pull := ee.comp (X 0) dy.hasFDerivAt
  simp only [Function.comp_def] at pull
  rw [iy] at pull
  refine ⟨by simp [Y0,W0],pull,?_⟩
  rw [pull.fderiv,planeMatrix_comp,planeMatrix_comp,(planeMatrix_equiv C).2]


/-- A concrete diagonal rescaling of the real plane gives the conjugacy to the
quarter turn and preserves the exact determinant −η. -/
theorem observed_matrix_quarter_turn {η : ℝ} (neg : η < 0) (C : M) (hC : C.det ≠ 0) :
    let L := C * (!![0,1;η,0] : M) * C⁻¹
    L.trace = 0 ∧ L.det = -η ∧
    ∃ S : M, S.det ≠ 0 ∧ L = S * (Real.sqrt (-η) • (!![0,-1;1,0] : M)) * S⁻¹ := by
  let A : M := !![0,1;η,0]
  let J : M := !![0,-1;1,0]
  let w := Real.sqrt (-η)
  let D : M := !![1,0;0,-w]
  have wp : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have sq : w^2 = -η := Real.sq_sqrt (by linarith)
  have ddet : D.det ≠ 0 := by simpa [D,Matrix.det_fin_two_of] using wp.ne'
  have inter : A * D = D * (w • J) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,D,J,Matrix.mul_apply,Fin.sum_univ_two]
    nlinarith
  have simA : A = D * (w • J) * D⁻¹ := by
    rw [← inter,D.mul_nonsing_inv_cancel_right A (isUnit_iff_ne_zero.mpr ddet)]
  have simL : C * A * C⁻¹ = (C*D) * (w • J) * (C*D)⁻¹ := by
    rw [simA,Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
  have dS : (C*D).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hC ddet
  have invC := isUnit_iff_ne_zero.mpr hC
  have detL : (C*A*C⁻¹).det = -η := by
    calc
      _ = (C⁻¹.det * C.det) * A.det := by simp only [Matrix.det_mul]; ring
      _ = -η := by rw [C.det_nonsing_inv_mul_det invC, one_mul]; simp [A,Matrix.det_fin_two_of]
  exact ⟨(normal_matrix_of_conjugate_quarter_turn dS wp.ne' simL).1,detL,C*D,dS,simL⟩


/-- The intrinsic axis frequency applies after every smooth phase-independent
normal coordinate change. The expression for W is the pushed *actual* magnetic
velocity, with its derivative evaluated at the reparameterized axis mark. -/
theorem observed_reparametrization_gives_normal_matrix {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ η : ℝ, η < 0 ∧ ∀ (F : Plane → V) (H : ℝ), F 0 ∈ Ω → grad ψ (F 0) = 0 →
      DifferentiableAt ℝ F 0 → (magneticLabels B H ∘ F =ᶠ[𝓝 0] id) →
      ∀ (X Y : Plane → Plane) (C : Plane ≃L[ℝ] Plane), ContDiffAt ℝ 2 X 0 →
      HasFDerivAt X C.toContinuousLinearMap 0 → Y (X 0) = 0 → DifferentiableAt ℝ Y (X 0) →
      (X ∘ Y =ᶠ[𝓝 (X 0)] id) →
      let W := fun v => fderiv ℝ X (Y v) (observedVelocity B (F (Y v)))
      let L := planeMatrix (fderiv ℝ W (X 0))
      W (X 0) = 0 ∧ DifferentiableAt ℝ W (X 0) ∧
      L = planeMatrix C.toContinuousLinearMap * (!![0,1;η,0] : M) * (planeMatrix C.toContinuousLinearMap)⁻¹ ∧
      L.trace = 0 ∧ L.det = -η ∧
      ∃ S : M, S.det ≠ 0 ∧ L = S * (Real.sqrt (-η) • (!![0,-1;1,0] : M)) * S⁻¹ := by
  obtain ⟨η,neg,label⟩ := magnetic_label_velocity_linearization ho he hq
  refine ⟨η,neg,?_⟩
  intro F H mem crit sd chart X Y C Xreg Xder Y0 Yreg inv
  obtain ⟨W0,dW⟩ := label F H mem crit sd chart
  obtain ⟨zero,der,sim⟩ := reparametrized_velocity_linearization W0 dW Xreg Xder Y0 Yreg inv
  rw [labelOscillator_matrix] at sim
  refine ⟨zero,der.differentiableAt,sim,?_⟩
  dsimp only
  rw [show planeMatrix (fderiv ℝ (fun v => fderiv ℝ X (Y v) (observedVelocity B (F (Y v)))) (X 0))
    = _ from sim]
  exact observed_matrix_quarter_turn neg _ (planeMatrix_equiv C).1

/-- The first homogeneous Taylor terms passed to the physical strain equations
are the two rows of the matrix of the actual normal-component slice derivative. -/
theorem normal_first_terms_of_slice_derivative {a b : Cyl → ℝ} {φ : ℝ} {A : Plane →L[ℝ] Plane}
    (ha : DifferentiableAt ℝ a (φ,(0,0))) (hb : DifferentiableAt ℝ b (φ,(0,0)))
    (h : HasFDerivAt (fun w : Plane => (a (φ,w),b (φ,w))) A 0) (p : Plane) :
    transverseTerm 1 a φ p = linR (planeMatrix A) p ∧ transverseTerm 1 b φ p = linZ (planeMatrix A) p := by
  have ins := hasFDerivAt_prodMk_right (𝕜 := ℝ) φ (0 : Plane)
  have d := (ha.hasFDerivAt.comp 0 ins).prodMk (hb.hasFDerivAt.comp 0 ins)
  have e := h.unique d
  have x : A (1,0) = (dir ex a (φ,(0,0)),dir ex b (φ,(0,0))) :=
    DFunLike.congr_fun e (1,0)
  have y : A (0,1) = (dir ey a (φ,(0,0)),dir ey b (φ,(0,0))) :=
    DFunLike.congr_fun e (0,1)
  simp [transverseTerm_one_apply,linR,linZ,planeMatrix,x,y]

/-- The physical input itself supplies one smooth periodic flow chart with
magnetic observation labels on which *every* axis slice has the same negative
restoring parameter. Both axis coverage and the common return are retained. -/
theorem periodic_flow_tube_with_observed_linearization {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (J : Set ℝ) (r T H η : ℝ) (F : Cyl → V), 0<r ∧ 0<T ∧ T∈J ∧ 0<H ∧ η<0 ∧
      GeneratorFlowPatch Ω u J (ball 0 r) F ∧ ContDiffOn ℝ ∞ F (J ×ˢ ball 0 r) ∧
      (∀ q ∈ J ×ˢ ball 0 r, magneticLabels B H (F q) = q.2) ∧
      {x ∈ closure Ω | grad ψ x = 0} = (fun t : ℝ => F (t,0)) '' J ∧
      (∀ w ∈ ball 0 r, F (T,w) = F (0,w)) ∧
      ∀ t ∈ J, observedVelocity B (F (t,0)) = 0 ∧
        HasFDerivAt (fun w : Plane => observedVelocity B (F (t,w))) (labelOscillator η) 0 := by
  obtain ⟨J,r,T,H,F,hr,hT,mT,hH,patch,sm,labels,axis,ret,_⟩ :=
    strongQS_axis_regular_periodic_flow_tube ho he hq
  obtain ⟨η,neg,law⟩ := magnetic_label_velocity_linearization ho he hq
  refine ⟨J,r,T,H,η,F,hr,hT,mT,hH,neg,patch,sm,labels,axis,ret,?_⟩
  intro t ht
  have mq : (t,(0 : Plane)) ∈ J ×ˢ ball 0 r := ⟨ht,mem_ball_self hr⟩
  have ax : F (t,0) ∈ {x ∈ closure Ω | grad ψ x = 0} := by
    rw [axis]; exact ⟨t,ht,rfl⟩
  have funD := (sm.contDiffAt ((patch.timeOpen.prod isOpen_ball).mem_nhds mq)).differentiableAt (by simp)
  apply law (fun w : Plane => F (t,w)) H (patch.inside _ mq) ax.2
  · exact funD.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (0 : Plane)).differentiableAt
  · exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) fun w hw => labels (t,w) ⟨ht,hw⟩

#print axioms periodic_flow_tube_with_observed_linearization
#print axioms magneticLabels_velocity
#print axioms magnetic_label_velocity_linearization
#print axioms planeMatrix_apply
#print axioms labelOscillator_matrix
#print axioms reparametrized_velocity_linearization
#print axioms observed_matrix_quarter_turn
#print axioms observed_reparametrization_gives_normal_matrix
#print axioms normal_first_terms_of_slice_derivative
end QSR.TokamakTaylor
