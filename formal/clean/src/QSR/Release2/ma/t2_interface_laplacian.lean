import QSR.Release2.base.t1_second_order_norms
import QSR.TokamakRegularInterface
import QSR.TokamakPhysicalLaplacian

/-! The first-order physical right hand side of the Laplacian at a regular
flux point. All coefficients on a single open patch work for every rotation. -/
noncomputable section
namespace QSR.TokamakInterfaceLaplacian
open QSR.Target QSR.LocalJet QSR.Current QSR.Rotation QSR.RotationCurl
open QSR.RotationVariation QSR.FluxTransport Filter Set Matrix
open scoped ContDiff Topology
open private curlL current_eq from QSR.Current
open private deriv_smooth lambda_smooth from QSR.TokamakRegularInterface
open private smooth_applied from QSR.TokamakPhysicalLaplacian

private theorem differentiated_system {U Vp : Field} {d δ : Scalar}
    {A : V → V →L[ℝ] ℝ} {H : V → V →L[ℝ] V} {x : V}
    (su : ContDiffAt ℝ ∞ U x) (sv : ContDiffAt ℝ ∞ Vp x)
    (sd : ContDiffAt ℝ ∞ d x) (ss : ContDiffAt ℝ ∞ δ x)
    (sA : ContDiffAt ℝ ∞ A x) (sH : ContDiffAt ℝ ∞ H x)
    (eqD : (fun y => (fieldJet U y).trace) =ᶠ[𝓝 x] fun y => d y*δ y+A y (U y))
    (eqC : current U =ᶠ[𝓝 x] fun y => δ y • Vp y+H y (U y)) :
    tokamakLaplacian U x =
      (coordGradient.comp (tokamakAppliedJet A x) - curlL.comp (tokamakAppliedJet H x))
        (U x,fderiv ℝ U x) + δ x • (grad d x-current Vp x) +
      (((d x • ContinuousLinearMap.id ℝ V)+crossCLM (Vp x)).comp coordGradient) (fderiv ℝ δ x) := by
  have du := su.differentiableAt (by simp)
  have da := sA.differentiableAt (by simp)
  have dh := sH.differentiableAt (by simp)
  have eqn := tokamak_laplacian_from_div_curl (su.of_le (show (2:WithTop ℕ∞)≤∞ by decide))
    (sv.differentiableAt (by simp)) (sd.differentiableAt (by simp))
    (ss.differentiableAt (by simp)) (da.clm_apply du) (dh.clm_apply du) eqD eqC
  have gr : grad (fun y => A y (U y)) x = coordGradient (tokamakAppliedJet A x (U x,fderiv ℝ U x)) := by
    rw [tokamak_applied_jet_eq da du]; rfl
  have cu : current (fun y => H y (U y)) x = curlL (tokamakAppliedJet H x (U x,fderiv ℝ U x)) := by
    rw [current_eq,tokamak_applied_jet_eq dh du]; rfl
  rw [eqn,gr,cu]
  change _ = _ - _ + _ + (d x • grad δ x + Vp x ×₃ grad δ x)
  rw [←cross_anticomm (grad δ x) (Vp x)]
  abel

private theorem physical_coefficients {Ω : Set V} {B u : Field} {p ψ : Scalar} {P C : ℝ → ℝ} {x : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (reg : ∀ᶠ y in 𝓝 x, TokamakRegularProfileAt Ω B u p ψ P C y) :
    ∃ (d : Scalar) (Vp : Field) (D : V → V →L[ℝ] ℝ) (H : V → V →L[ℝ] V),
      ∀ᶠ y in 𝓝 x, y∈Ω ∧ ContDiffAt ℝ ∞ d y ∧ ContDiffAt ℝ ∞ Vp y ∧
        ContDiffAt ℝ ∞ D y ∧ ContDiffAt ℝ ∞ H y ∧ ∀ a o : V,
        let U := corrected (K a o) B p
        let δ := act (K a o) ψ y
        (fieldJet U y).trace=d y*δ+D y (U y) ∧ current U y=δ • Vp y+H y (U y) := by
  let t := fun y => deriv P (ψ y)
  let lh := tokamakRegularLambdaStrength P C ψ B
  let lr := tokamakRegularLambdaFlux P C ψ B
  let η := fun y => lr y-2*t y*lh y
  let M : V → V →L[ℝ] ℝ := 0
  let N := fun y => (2*lh y) • dotCLM (B y)
  refine ⟨tokamakSystemScalar B t,tokamakSystemVector B p t η,tokamakSystemDivLower B p M,
    tokamakSystemCurlLower B p M N,?_⟩
  filter_upwards [reg,reg.eventually_nhds] with y pt nearPt
  have sb := smoothAt_of_near equ.smoothB (subset_closure pt.mem)
  have sψ := smoothAt_of_near qs.flux.smoothFlux (subset_closure pt.mem)
  have sh : ContDiffAt ℝ ∞ (strength B) y := (dotCLM.contDiff.contDiffAt.comp y sb).clm_apply sb
  have sl := lambda_smooth pt.smoothP pt.smoothC
    (show strength B y≠0 from dotProduct_self_eq_zero.not.mpr (equ.nonzero _ (subset_closure pt.mem)))
  have partialSmooth (w : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (tokamakRegularLambda P C)
      (ψ z,strength B z) w) y :=
    (((sl.fderiv_right (m:=∞) (by simp)).comp y (sψ.prodMk sh)).clm_apply contDiffAt_const)
  have st : ContDiffAt ℝ ∞ t y := (deriv_smooth pt.smoothP).comp y sψ
  have se : ContDiffAt ℝ ∞ η y := (partialSmooth (1,0)).sub (((contDiffAt_const.mul st).mul (partialSmooth (0,1))))
  have sn : ContDiffAt ℝ ∞ N y := (contDiffAt_const.mul (partialSmooth (0,1))).smul (dotCLM.contDiff.contDiffAt.comp y sb)
  obtain ⟨sd,sv,sD,sH⟩ := tokamak_corrected_system_coefficients_smooth equ (subset_closure pt.mem)
    st se (show ContDiffAt ℝ ∞ M y from contDiffAt_const) sn
  refine ⟨pt.mem,sd,sv,sD,sH,?_⟩
  intro a o U δ
  obtain ⟨_,dd,cc⟩ := tokamak_regular_div_curl_transport dom equ qs nearPt a o
  constructor
  · rw [dd]
    have ep := DFunLike.congr_fun pt.dp (U y)
    change fderiv ℝ p y (U y) = t y * fderiv ℝ ψ y (U y) at ep
    rw [←eval_grad ψ y (U y)] at ep
    change _ = -(t y*alongB B y/strength B y^2)*δ +
      (-(1/strength B y)*fderiv ℝ p y (U y) - (alongB B y/strength B y^2)*0)
    rw [ep]
    ring
  · rw [cc]
    rw [←cross_anticomm (grad p y) (U y)]
    change _ = δ • (η y • B y+(t y/strength B y^2) • (B y ×₃ grad (totalPressure p B) y))+
      (currentRatio B y • U y+((2*lh y)*(B y ⬝ᵥ U y)) • B y-
        (1/strength B y) • (grad p y ×₃ U y)-
        (2/strength B y^2) • ((B y ⬝ᵥ U y) • (B y ×₃ grad p y))+
        (1/strength B y^2) • ((0:ℝ) • (B y ×₃ grad (totalPressure p B) y)))
    ext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    dsimp only [U,δ,η,t,lh,lr]
    ring

/-- The local coefficient fields and all their derivatives depend only on
the physical input and the marked regular point, uniformly in the rotation. -/
theorem regular_laplacian_first_jet {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : x∈Ω) (regular : grad ψ x≠0) :
    ∃ (E : V → TokamakFirstJet →L[ℝ] V) (G : Field) (L : V → (V →L[ℝ] ℝ) →L[ℝ] V),
      ∀ᶠ y in 𝓝 x, y∈Ω ∧ ContDiffAt ℝ ∞ E y ∧ ContDiffAt ℝ ∞ G y ∧ ContDiffAt ℝ ∞ L y ∧
        ∀ a o : V, let U := corrected (K a o) B p
                   let δ := act (K a o) ψ
                   tokamakLaplacian U y = E y (U y,fderiv ℝ U y)+δ y • G y+L y (fderiv ℝ δ y) := by
  obtain ⟨P,_,prof⟩ := strongQS_regular_interface_profiles dom equ qs
  obtain ⟨C,reg⟩ := prof x inside regular
  obtain ⟨d,Vp,D,H,h⟩ := physical_coefficients dom equ qs reg
  refine ⟨fun y => coordGradient.comp (tokamakAppliedJet D y)-curlL.comp (tokamakAppliedJet H y),
    fun y => grad d y-current Vp y, fun y => (d y • ContinuousLinearMap.id ℝ V+crossCLM (Vp y)).comp coordGradient,?_⟩
  filter_upwards [h,h.eventually_nhds] with y hy nearHy
  obtain ⟨yi,sd,sv,sD,sH,point⟩ := hy
  refine ⟨yi,(contDiffAt_const.clm_comp (smooth_applied sD)).sub (contDiffAt_const.clm_comp (smooth_applied sH)),
    (coordGradient.contDiff.contDiffAt.comp y (sd.fderiv_right (m:=∞) (by simp))).sub (current_smoothAt sv),
    ((sd.smul contDiffAt_const).add (crossCLM.contDiff.contDiffAt.comp y sv)).clm_comp contDiffAt_const,?_⟩
  intro a o U δ
  have su := (tokamak_corrected_regular equ (subset_closure yi) a o).1
  have sψ := smoothAt_of_near qs.flux.smoothFlux (subset_closure yi)
  have sX : ContDiffAt ℝ ∞ (K a o) y := (crossCLM a).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)
  have ss : ContDiffAt ℝ ∞ δ y := (sψ.fderiv_right (m:=∞) (by simp)).clm_apply sX
  exact differentiated_system su sv sd ss sD sH
    (nearHy.mono fun z hz => (hz.2.2.2.2.2 a o).1) (nearHy.mono fun z hz => (hz.2.2.2.2.2 a o).2)

private theorem norm_near {F : Type*} [NormedAddCommGroup F] {f : V → F} {z : V} {M : ℝ}
    (h : ContinuousAt f z) (bound : ‖f z‖<M) : ∀ᶠ y in 𝓝 z, ‖f y‖<M :=
  h.norm.eventually_lt continuousAt_const bound

/-- A single open patch and constant dominate the three first-order
physical terms. The bound includes all rotations and both sides of a
regular flux surface. No nonvanishing condition on pressure or B·u enters. -/
theorem regular_laplacian_bound {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : x∈Ω) (regular : grad ψ x≠0) :
    ∃ (O : Set V) (M : ℝ), IsOpen O ∧ x∈O ∧ O⊆Ω ∧ 0<M ∧ ∀ y∈O, ∀ a o : V,
      let U := corrected (K a o) B p
      let δ := act (K a o) ψ
      ‖tokamakLaplacian U y‖ ≤ M*(‖U y‖+‖fderiv ℝ U y‖+‖δ y‖+‖fderiv ℝ δ y‖) := by
  obtain ⟨E,G,L,patch⟩ := regular_laplacian_first_jet dom equ qs inside regular
  let M := ‖E x‖+‖G x‖+‖L x‖+1
  have hM : 0<M := by dsimp [M]; positivity
  have e : ‖E x‖<M := by dsimp [M]; linarith [norm_nonneg (G x),norm_nonneg (L x)]
  have g : ‖G x‖<M := by dsimp [M]; linarith [norm_nonneg (E x),norm_nonneg (L x)]
  have l : ‖L x‖<M := by dsimp [M]; linarith [norm_nonneg (E x),norm_nonneg (G x)]
  have se : ContDiffAt ℝ ∞ E x := patch.self_of_nhds.2.1
  have sg : ContDiffAt ℝ ∞ G x := patch.self_of_nhds.2.2.1
  have sl : ContDiffAt ℝ ∞ L x := patch.self_of_nhds.2.2.2.1
  have be : ∀ᶠ y in 𝓝 x, ‖E y‖<M := norm_near (f:=E) se.continuousAt e
  have bg : ∀ᶠ y in 𝓝 x, ‖G y‖<M := norm_near (f:=G) sg.continuousAt g
  have bl : ∀ᶠ y in 𝓝 x, ‖L y‖<M := norm_near (f:=L) sl.continuousAt l
  have localBound := patch.and (be.and (bg.and bl))
  obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp localBound
  refine ⟨O,M,op,mem,fun y h => (sub h).1.1,hM,?_⟩
  intro y hy a o U δ
  obtain ⟨⟨_,_,_,_,identity⟩,eb,gb,lb⟩ := sub hy
  obtain eqn := identity a o
  change tokamakLaplacian U y = _ at eqn
  rw [eqn]
  have je : ‖(U y,fderiv ℝ U y)‖≤‖U y‖+‖fderiv ℝ U y‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc
    _ ≤ (‖E y (U y,fderiv ℝ U y)‖+‖δ y • G y‖)+‖L y (fderiv ℝ δ y)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (M*(‖U y‖+‖fderiv ℝ U y‖)+‖δ y‖*M)+M*‖fderiv ℝ δ y‖ :=
      add_le_add (add_le_add ((E y).le_opNorm _ |>.trans (mul_le_mul eb.le je (norm_nonneg _) hM.le))
        ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left gb.le (norm_nonneg _))))
        ((L y).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right lb.le (norm_nonneg _)))
    _ = _ := by ring

open T1SecondOrderNorms
open private reconstruct from QSR.Local
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private componentTrace_correct from QSR.TokamakFourthOrderInequality

private theorem vec_sq (v : V) : ‖v‖^2≤∑ j,(v j)^2 := by
  have pos : 0≤v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have h := pow_le_pow_left₀ (norm_nonneg _) (physical_norm_bounds v).1 2
  change ‖v‖^2≤(Real.sqrt (v ⬝ᵥ v))^2 at h
  rw [Real.sq_sqrt pos] at h
  simpa only [dotProduct,←sq] using h

private theorem derivative_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : V →L[ℝ] F) : ‖A‖^2≤3*∑ j,‖A (basisVec j)‖^2 := by
  have bound : ‖A‖≤∑ j,‖A (basisVec j)‖ := by
    apply A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    intro v
    have e : A v=∑ j,v j • A (basisVec j) := calc
      _ = A (∑ j, v j • basisVec j) := congrArg A (reconstruct v).symm
      _ = _ := by simp
    rw [e,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans (by
    simpa using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j => ‖A (basisVec j)‖)))

private theorem component_laplacian {O : Set V} {U : Field} (op : IsOpen O)
    (sm : ∀ y∈O, ContDiffAt ℝ ∞ U y) (i : Fin 3) {y : V} (hy : y∈O) :
    tokamakLaplacian (fun z => U z i) y=tokamakLaplacian U y i := by
  refine Eq.trans ?_ (componentTrace_correct op sm i hy).symm
  let f : Scalar := fun z => U z i
  have s : ContDiffAt ℝ ∞ f y := contDiffAt_pi.mp (sm y hy) i
  have ds := (s.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  change (∑ j : Fin 3, fderiv ℝ (fderiv ℝ f) y (basisVec j) (basisVec j)) =
    ∑ j : Fin 3, fderiv ℝ (fun z => fderiv ℝ f z (basisVec j)) y (basisVec j)
  apply Finset.sum_congr rfl
  intro j _
  exact (DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).hasFDerivAt.comp y ds.hasFDerivAt).fderiv)
    (basisVec j)).symm

private theorem scalar_first_sq (f : Scalar) (y : V) : ‖fderiv ℝ f y‖^2≤3*coordinateSquare 1 f y := by
  simpa only [Real.norm_eq_abs,sq_abs,coordinateSquare,Matrix.cons_val_one,Matrix.cons_val_zero,dotProduct,←sq,grad] using
    derivative_sq (fderiv ℝ f y)

private theorem field_first_sq {U : Field} {y : V} (sm : ContDiffAt ℝ ∞ U y) :
    ‖fderiv ℝ U y‖^2≤3*∑ k,coordinateSquare 1 (fun z => U z k) y := by
  apply (derivative_sq (fderiv ℝ U y)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Finset.sum_le_sum fun j _ => vec_sq (fderiv ℝ U y (basisVec j))).trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ j,(fderiv ℝ U y (basisVec j) k)^2)=∑ j,(grad (fun z => U z k) y j)*(grad (fun z => U z k) y j)
  apply Finset.sum_congr rfl
  intro j _
  have eqn := DFunLike.congr_fun (((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).hasFDerivAt.comp y
    (sm.differentiableAt (by simp)).hasFDerivAt).fderiv) (basisVec j)
  change fderiv ℝ (fun z => U z k) y (basisVec j)=fderiv ℝ U y (basisVec j) k at eqn
  simp [grad,eqn,pow_two]

/-- The same uniform physical estimate in the scalar Cartesian squares
appearing in the weighted Laplacian and transport inequalities. -/
theorem regular_laplacian_coordinate_bound {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : x∈Ω) (regular : grad ψ x≠0) :
    ∃ (O : Set V) (C : ℝ), IsOpen O ∧ x∈O ∧ O⊆Ω ∧ 0<C ∧ ∀ y∈O, ∀ a o : V,
      let U := corrected (K a o) B p
      let δ := act (K a o) ψ
      ∀ i : Fin 3, (tokamakLaplacian (fun z => U z i) y)^2 ≤
        C*((∑ k, (coordinateSquare 0 (fun z => U z k) y+coordinateSquare 1 (fun z => U z k) y))+
          coordinateSquare 0 δ y+coordinateSquare 1 δ y) := by
  obtain ⟨O,M,op,mem,sub,mp,bound⟩ := regular_laplacian_bound dom equ qs inside regular
  refine ⟨O,12*M^2,op,mem,sub,by positivity,?_⟩
  intro y hy a o U δ i
  have su (z : V) (hz : z∈O) := (tokamak_corrected_regular equ (subset_closure (sub hz)) a o).1
  rw [component_laplacian op su i hy,Finset.sum_add_distrib]
  have comp := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (tokamakLaplacian U y) i) 2
  rw [Real.norm_eq_abs,sq_abs] at comp
  have raw := comp.trans (pow_le_pow_left₀ (norm_nonneg _) (bound y hy a o) 2)
  rw [mul_pow] at raw
  have m : ‖U y‖^2≤∑ k,coordinateSquare 0 (fun z => U z k) y := vec_sq (U y)
  have d := field_first_sq (su y hy)
  have s : ‖δ y‖^2=coordinateSquare 0 δ y := by change ‖δ y‖^2=(δ y)^2; rw [Real.norm_eq_abs,sq_abs]
  have v := scalar_first_sq δ y
  have four (a b c d : ℝ) : (a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have scale : (‖U y‖+‖fderiv ℝ U y‖+‖δ y‖+‖fderiv ℝ δ y‖)^2 ≤
      12*((∑ k,coordinateSquare 0 (fun z => U z k) y)+(∑ k,coordinateSquare 1 (fun z => U z k) y)+
          coordinateSquare 0 δ y+coordinateSquare 1 δ y) := by
    apply (four _ _ _ _).trans
    change ‖fderiv ℝ U y‖^2≤3*∑ k,coordinateSquare 1 (fun z => U z k) y at d
    linarith only [m,d,s,v,sq_nonneg ‖U y‖,sq_nonneg ‖δ y‖]
  exact raw.trans ((mul_le_mul_of_nonneg_left scale (sq_nonneg M)).trans_eq (by ring))
  
#print axioms regular_laplacian_first_jet
#print axioms regular_laplacian_bound
#print axioms regular_laplacian_coordinate_bound
end QSR.TokamakInterfaceLaplacian
