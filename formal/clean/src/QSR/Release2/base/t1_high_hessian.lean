import QSR.Release2.base.t1_radial_hessian
import QSR.Release2.base.t1_low_sector_adapter

/-! Retaining the radial Hessian multiplier on the flat trace avoids the
large-frequency loss when the physical principal matrix replaces the identity. -/
noncomputable section
namespace T1HighHessian
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy QSR.TokamakScalarCommutator
open T1RadialHessian T1FlatGradient T1LowPerturbation MeasureTheory Filter Set Matrix
open scoped Topology ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private density_scalings corrections nine mu_smooth smooth_d from QSR.Release2.base.t1_radial_hessian
open private div_gradient_laplacian grad_smooth from QSR.Release2.base.t1_flat_gradient
open private trace_flat from QSR.TokamakRellichMultiplier
open private len_sq from QSR.TokamakRellichPerturbation
open private abs_dot_bound from QSR.TokamakSmoothSymbol
open private partial_germ_zero trace_of_smooth weight_smooth_product from QSR.TokamakHessianEnergy
open private integrate_near_test div_smooth from QSR.TokamakRellich
open private entry_bound nine_sq physical_matrix sum_cont integr_near from QSR.Release2.base.t1_low_perturbation

private theorem trace_keeps_kappa {L k : ℝ} {o x : V} {w : Scalar} (sw : ContDiff ℝ ∞ w)
    (hr : 0 < cartLength (x-o)) (hh : 0 ≤ k*cartLength (x-o)) (hs : 1 ≤ L-k*cartLength (x-o))
    (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o)) :
    (radialKappa L k o x * tokamakLaplacian w x)^2 ≤
      3*(radialKappa L k o x * flatConjugate (radialPhase L k o) w x)^2 + 12*(zeroEnergy L k o w x+gradEnergy k o w x) := by
  let r := cartLength (x-o)
  let h := k*r
  let s := L-h
  let K := radialKappa L k o x
  let φ := radialPhase L k o
  let F := flatConjugate φ w x
  let X := grad w x
  let g := grad φ x
  let u := K/r^2*|w x|
  let v := K/r*cartLength X
  change 0 ≤ h at hh
  change 1 ≤ s at hs
  change h ≤ s at cap
  have sn : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have kn : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) sn.le
  have q : 0 ≤ s^2+s-h := by linarith only [sq_nonneg s, cap]
  have ss : s ≤ s^2 := by nlinarith only [sq_nonneg (s-1),hs]
  have qp : s^2+s-h ≤ 2*s^2 := by linarith
  have gl : cartLength g = s/r := (radial_weight_data L k o x hr hh cap).1
  have gg : g ⬝ᵥ g = (s/r)^2 := by rw [← len_sq,gl]
  have dd : div (grad φ) x = (h-s)/r^2 := by
    have tr := trace_flat L k o x hr
    convert tr using 1
    dsimp [s,h,r]; ring
  let B := K*(g ⬝ᵥ X)
  let C := K*((s^2+s-h)/r^2)*w x
  have Lf : K * tokamakLaplacian w x = K*F+2*B-C := by
    dsimp only [F,flatConjugate,B,C]
    change _ = K*(div (grad w) x - 2*(g ⬝ᵥ X) + (g ⬝ᵥ g-div (grad φ) x)*w x) + _ - _
    rw [div_gradient_laplacian sw.contDiffAt,gg,dd]
    ring
  have B1 : |B| ≤ s*v := by
    rw [show B = K*(g ⬝ᵥ X) by rfl,abs_mul,abs_of_nonneg kn]
    have m := mul_le_mul_of_nonneg_left (abs_dot_bound g X) kn
    rw [gl] at m
    exact m.trans_eq (by dsimp [v]; ring)
  have C1 : |C| ≤ 2*s^2*u := by
    simp only [C,abs_mul,abs_of_nonneg kn,abs_div,abs_of_nonneg q,abs_of_nonneg (sq_nonneg r)]
    have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right qp (sq_nonneg r)) kn) (abs_nonneg (w x))
    exact v.trans_eq (by dsimp [u]; ring)
  have B2 := pow_le_pow_left₀ (abs_nonneg _) B1 2
  have C2 := pow_le_pow_left₀ (abs_nonneg _) C1 2
  rw [sq_abs] at B2 C2
  obtain ⟨G,Z⟩ := density_scalings w hr hh hs cap
  change gradEnergy k o w x = s^2*v^2 at G
  change zeroEnergy L k o w x = s^4*u^2 at Z
  change (K*tokamakLaplacian w x)^2 ≤ 3*(K*F)^2+12*(zeroEnergy L k o w x+gradEnergy k o w x)
  rw [Lf,Z,G]
  nlinarith only [B2,C2,sq_nonneg (K*F-2*B),sq_nonneg (K*F+C),sq_nonneg (2*B+C)]


private theorem conjugated_hessian_weighted_trace {L k : ℝ} {o : V} {w : Scalar}
    (cw : HasCompactSupport w) (sw : ContDiff ℝ ∞ w)
    (sector : ∀ x ∈ tsupport w, let r := cartLength (x-o)
      0 < r ∧ 0 ≤ k*r ∧ 1 ≤ L-k*r ∧ k*r ≤ L-k*r) :
    (∫ x, ∑ i, ∑ j, (radialKappa L k o x*second i j w x)^2) ≤
    12*(∫ x, (radialKappa L k o x*(Real.exp (radialPhase L k o x)*tokamakLaplacian
      (fun y => Real.exp (-radialPhase L k o y)*w y) x))^2) +
    17328*((∫ x, zeroEnergy L k o w x)+(∫ x, gradEnergy k o w x)) := by
  let φ := radialPhase L k o
  let K := radialKappa L k o
  let μ := radialSum 1 k o
  let F := fun x => K x * flatConjugate φ w x
  let Z := zeroEnergy L k o w
  let G := gradEnergy k o w
  let c := weightCorrection K w
  let d := fun x => (∑ i, c i i x)^2
  let e := fun x => ∑ i, ∑ j, c i j x^2
  let Y := fun x => (K x*tokamakLaplacian w x)^2
  have localK {x} (hx : x∈tsupport w) : ContDiffAt ℝ ∞ K x := by
    obtain ⟨r,h,s,_⟩ := sector x hx
    exact radial_kappa_smooth r (by linarith) (by linarith)
  have gone {x} (hx : x ∉ tsupport w) :
      w x = 0 ∧ grad w x = 0 ∧ tokamakLaplacian w x = 0 ∧ F x = 0 ∧ ∀ i j, c i j x = 0 := by
    have wz := not_mem_tsupport_iff_eventuallyEq.mp hx
    have dz (i : Fin 3) := partial_germ_zero wz i
    have gz : grad w x = 0 := funext fun i => (dz i).self_of_nhds
    have hz (i j : Fin 3) : second i j w x = 0 := (partial_germ_zero (dz j) i).self_of_nhds
    have lap : tokamakLaplacian w x = 0 := by rw [← trace_of_smooth sw]; simp only [hz,Finset.sum_const_zero]
    exact ⟨wz.self_of_nhds,gz,lap,by simp [F,flatConjugate,div_gradient_laplacian sw.contDiffAt,gz,lap,wz.self_of_nhds],
      fun i j => by simp [c,weightCorrection,coefficientTerms,wz.self_of_nhds,(dz i).self_of_nhds,(dz j).self_of_nhds]⟩
  have intTest (f : Scalar) (onTest : ∀ x∈tsupport w, ContinuousAt f x)
      (outside : ∀ x∉tsupport w, f x=0) : Integrable f := by
    apply integrate_near_test cw onTest
    intro x hx
    filter_upwards [(isClosed_tsupport (f:=w)).isOpen_compl.mem_nhds hx] with y hy using outside y hy
  have pointreg {x} (hx : x ∈ tsupport w) :
      ContinuousAt Z x ∧ ContinuousAt G x ∧ ContinuousAt F x ∧ ContinuousAt Y x ∧ ∀ i j, ContinuousAt (c i j) x := by
    obtain ⟨r,_,_,_⟩ := sector x hx
    have kw := localK hx
    have ww := sw.contDiffAt (x:=x)
    have wf := grad_smooth ww
    have sf := radial_phase_smooth L k o x r
    have gf := grad_smooth sf
    have mu := (mu_smooth (k:=k) r).continuousAt
    have X := ((dotCLM.contDiff.contDiffAt.comp x wf).clm_apply wf).continuousAt
    have g := ((dotCLM.contDiff.contDiffAt.comp x gf).clm_apply gf).continuousAt
    have gx := ((dotCLM.contDiff.contDiffAt.comp x gf).clm_apply wf).continuousAt
    have la : ContinuousAt (tokamakLaplacian w) x := by
      have eq : tokamakLaplacian w = div (grad w) := funext fun _ => (div_gradient_laplacian sw.contDiffAt).symm
      rw [eq]
      exact (div_smooth wf).continuousAt
    refine ⟨(mu.mul g).mul (ww.continuousAt.pow 2),mu.mul X,
      kw.continuousAt.mul (((div_smooth wf).continuousAt.sub (continuousAt_const.mul gx)).add
        ((g.sub (div_smooth gf).continuousAt).mul ww.continuousAt)),(kw.continuousAt.mul la).pow 2,?_⟩
    intro i j
    exact (((((smooth_d (smooth_d kw j) i).mul ww).add ((smooth_d kw j).mul (smooth_d ww i))).add
      ((smooth_d kw i).mul (smooth_d ww j))).continuousAt)
  have zi := intTest Z (fun _ hx => (pointreg hx).1) (fun _ hx => by simp [Z,zeroEnergy,(gone hx).1])
  have gi := intTest G (fun _ hx => (pointreg hx).2.1) (fun _ hx => by simp [G,gradEnergy,(gone hx).2.1])
  have fi := intTest (fun x => F x^2) (fun _ hx => (pointreg hx).2.2.1.pow 2) (fun _ hx => by simp [(gone hx).2.2.2.1])
  have yi := intTest Y (fun _ hx => (pointreg hx).2.2.2.1) (fun _ hx => by simp [Y,(gone hx).2.2.1])
  have cs {x : V} {f : Fin 3 → Scalar} (h : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i, f i y) x := by
    simp only [Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)
  have di := intTest d (fun _ hx => (cs (fun i => (pointreg hx).2.2.2.2 i i)).pow 2)
    (fun _ hx => by simp [d,(gone hx).2.2.2.2])
  have ei := intTest e (fun _ hx => cs fun i => cs fun j =>
    ((pointreg hx).2.2.2.2 i j).pow 2) (fun _ hx => by simp [e,(gone hx).2.2.2.2])
  have ug : Integrable (fun x => Z x+G x) := zi.add gi
  have point (x : V) : Y x ≤ 3*F x^2+12*(Z x+G x) ∧ d x ≤ 2880*(Z x+G x) ∧ e x ≤ 2880*(Z x+G x) := by
    by_cases hx : x ∈ tsupport w
    · obtain ⟨r,h,s,cap⟩ := sector x hx
      obtain ⟨tr,all⟩ := nine (fun i j => c i j x) (320*(Z x+G x)) (corrections w r h s cap)
      exact ⟨trace_keeps_kappa sw r h s cap,tr.trans_eq (by ring),all.trans_eq (by ring)⟩
    · obtain ⟨wz,gz,lz,fz,cz⟩ := gone hx
      simp [Y,Z,G,zeroEnergy,gradEnergy,d,e,wz,gz,lz,fz,cz]
  have yb := integral_mono yi ((fi.const_mul 3).add (ug.const_mul 12)) (fun x => (point x).1)
  have db := integral_mono di (ug.const_mul 2880) (fun x => (point x).2.1)
  have eb := integral_mono ei (ug.const_mul 2880) (fun x => (point x).2.2)
  change (∫ x, Y x) ≤ ∫ x, 3*F x^2 + 12*(Z x+G x) at yb
  rw [integral_add (fi.const_mul 3) (ug.const_mul 12),integral_const_mul,integral_const_mul,integral_add zi gi] at yb
  simp only [integral_const_mul,integral_add zi gi] at db eb
  have recover := weighted_hessian_recovery sw cw (κ:=K) (fun _ hx => localK hx)
  change (∫ x, ∑ i, ∑ j, (K x*second i j w x)^2) ≤ 4*(∫ x, Y x)+4*(∫ x, d x)+2*(∫ x, e x) at recover
  have same (x : V) : K x*(Real.exp (φ x)*tokamakLaplacian (fun y => Real.exp (-φ y)*w y) x) = F x := by
    by_cases hx : x∈tsupport w
    · exact congrArg (K x * ·) (actual_flat_conjugate (radial_phase_smooth L k o x (sector x hx).1) sw.contDiffAt)
    · have eq : (fun y => Real.exp (-φ y)*w y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
      simp [tokamakLaplacian,eq.fderiv.fderiv_eq (𝕜:=ℝ),(gone hx).2.2.2.1]
  change _ ≤ 12*(∫ x, (K x*(Real.exp (φ x)*tokamakLaplacian (fun y => Real.exp (-φ y)*w y) x))^2) + 17328*((∫ x, Z x)+(∫ x, G x))
  simp_rw [same]
  linarith only [recover,yb,db,eb]

theorem raw_hessian_weighted_trace {L k : ℝ} {o : V} {w : Scalar} (cw : HasCompactSupport w) (sw : ContDiff ℝ ∞ w)
    (sector : ∀ x ∈ tsupport w, let r := cartLength (x-o)
      0 < r ∧ 0 ≤ k*r ∧ 1 ≤ L-k*r ∧ k*r ≤ L-k*r) :
    let K := radialKappa L k o
    let φ := radialPhase L k o
    let u := fun y => Real.exp (-φ y)*w y
    (∫ x, ∑ i, ∑ j, (K x*(Real.exp (φ x)*second i j u x))^2) ≤
      24*(∫ x, (K x*(Real.exp (φ x)*tokamakLaplacian u x))^2) + 34980*((∫ x, zeroEnergy L k o w x)+(∫ x, gradEnergy k o w x)) := by
  intro K φ u
  let Z := zeroEnergy L k o w
  let G := gradEnergy k o w
  let J := fun x => ∑ i, ∑ j, (K x*second i j w x)^2
  let R := fun x => ∑ i, ∑ j, (K x*(Real.exp (φ x)*second i j u x))^2
  have wzero (x : V) (hx : x∉tsupport w) := not_mem_tsupport_iff_eventuallyEq.mp hx
  have uzero {x : V} (hx : x∉tsupport w) : u =ᶠ[𝓝 x] 0 := (wzero x hx).mono fun y hy => by simp [u,hy]
  have gz {x : V} (hx : x∉tsupport w) : grad w x=0 := funext fun i => (partial_germ_zero (wzero x hx) i).self_of_nhds
  have seq0 {f : Scalar} {x : V} (h : f =ᶠ[𝓝 x] 0) (i j : Fin 3) : second i j f x=0 :=
    (partial_germ_zero (partial_germ_zero h j) i).self_of_nhds
  have sf {x : V} (hx : x∈tsupport w) : ContDiffAt ℝ ∞ φ x := radial_phase_smooth _ _ _ _ (sector x hx).1
  have sk {x : V} (hx : x∈tsupport w) : ContDiffAt ℝ ∞ K x := by
    obtain ⟨r,h,s,_⟩ := sector x hx
    exact radial_kappa_smooth r (by linarith) (by linarith)
  have zs {x : V} (hx : x∉tsupport w) : Z x=0 := by simp [Z,zeroEnergy,(wzero x hx).self_of_nhds]
  have gs {x : V} (hx : x∉tsupport w) : G x=0 := by simp [G,gradEnergy,gz hx]
  have js {x : V} (hx : x∉tsupport w) : J x=0 := by simp [J,seq0 (wzero x hx)]
  have rs {x : V} (hx : x∉tsupport w) : R x=0 := by simp [R,seq0 (uzero hx)]
  have integrable (f : Scalar) (ring : ∀ x∈tsupport w, ContinuousAt f x) (off : ∀ x∉tsupport w, f x=0) : Integrable f := by
    apply integrate_near_test cw ring
    intro x hx
    filter_upwards [(isClosed_tsupport (f:=w)).isOpen_compl.mem_nhds hx] with y hy using off y hy
  have zi := integrable Z (fun x hx =>
    (((mu_smooth (k:=k) (sector x hx).1).mul ((dotCLM.contDiff.contDiffAt.comp x (grad_smooth (sf hx))).clm_apply
      (grad_smooth (sf hx)))).mul (sw.contDiffAt.pow 2)).continuousAt) (fun _ => zs)
  have gi := integrable G (fun x hx =>
    ((mu_smooth (k:=k) (sector x hx).1).mul ((dotCLM.contDiff.contDiffAt.comp x (grad_smooth (sw.contDiffAt (x:=x)))).clm_apply
      (grad_smooth (sw.contDiffAt (x:=x))))).continuousAt) (fun _ => gs)
  have cs {x : V} {f : Fin 3 → Scalar} (h : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i, f i y) x := by
    simp only [Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)
  have ji := integrable J (fun _ hx => cs fun i => cs fun j => (((sk hx).mul (smooth_d (smooth_d sw.contDiffAt j) i)).pow 2).continuousAt)
    (fun _ => js)
  have ri := integrable R (fun x hx => cs fun i => cs fun j =>
    (((sk hx).mul ((sf hx).exp.mul (smooth_d (smooth_d ((sf hx).neg.exp.mul sw.contDiffAt) j) i))).pow 2).continuousAt)
    (fun _ => rs)
  have point (x : V) : R x ≤ 2*J x+324*(Z x+G x) := by
    by_cases hx : x∈tsupport w
    · calc
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (2*(K x*second i j w x)^2 + 36*(Z x+G x)) :=
           Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => raw_component_recovery sw sector hx i j
        _ = _ := by simp [J,Finset.sum_add_distrib,← Finset.mul_sum]; ring
    · rw [rs hx,js hx,zs hx,gs hx]; norm_num
  have ug : Integrable (fun x => Z x+G x) := zi.add gi
  have cmp := integral_mono ri ((ji.const_mul 2).add (ug.const_mul 324)) point
  change (∫ x, R x) ≤ ∫ x, 2*J x+324*(Z x+G x) at cmp
  rw [integral_add (ji.const_mul 2) (ug.const_mul 324),integral_const_mul,integral_const_mul,integral_add zi gi] at cmp
  have hess := conjugated_hessian_weighted_trace cw sw sector
  change (∫ x, J x) ≤ 12*(∫ x, (K x*(Real.exp (φ x)*tokamakLaplacian u x))^2)+17328*((∫ x, Z x)+(∫ x, G x)) at hess
  change (∫ x, R x) ≤ 24*(∫ x, (K x*(Real.exp (φ x)*tokamakLaplacian u x))^2)+34980*((∫ x, Z x)+(∫ x, G x))
  linarith only [cmp,hess]

private theorem weighted_matrix_error {B : Field} {p α u : Scalar} {x : V} {M r : ℝ}
    (su : ContDiff ℝ ∞ u) (K φ : ℝ)
    (ctrl : MatrixControl (tokamakPrincipalMatrix B p α x) (fderiv ℝ (tokamakPrincipalMatrix B p α) x) (M*r) M)
    (small : M*r ≤ 1/128) :
    (K*(Real.exp φ*(physicalPrincipal B p α u x-tokamakLaplacian u x)))^2 ≤
    (9/16384)*hessianLayer K φ u x := by
  let A := tokamakPrincipalMatrix B p α x
  let H := fun i j => K*(Real.exp φ*second i j u x)
  have rep : K*(Real.exp φ*(physicalPrincipal B p α u x-tokamakLaplacian u x)) =
      ∑ i, ∑ j, (A-1) i j*H i j := by
    rw [physical_matrix B p α su,← trace_of_smooth su]
    dsimp only [A,H]; simp [Fin.sum_univ_three,Matrix.one_apply]; ring
  have each (i j : Fin 3) : ((A-1) i j*H i j)^2 ≤ (1/128:ℝ)^2*(H i j)^2 := by
    have b := pow_le_pow_left₀ (abs_nonneg _) ((entry_bound ctrl i j).trans small) 2
    rw [sq_abs] at b
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right b (sq_nonneg _)
  rw [rep]
  calc
    _ ≤ 9*∑ i, ∑ j, ((A-1) i j*H i j)^2 := nine_sq _
    _ ≤ 9*∑ i, ∑ j, (1/128:ℝ)^2*(H i j)^2 := by gcongr with i _ j; exact each i j
    _ = _ := by simp only [hessianLayer,← Finset.mul_sum,H]; ring

/-- On the original principal coefficient patch, the error from replacing Δ by
P_nd is at most 432/16384 of the raw Hessian energy. No small-curvature
assumption is needed for this absorption. -/
theorem raw_hessian_physical_trace {B : Field} {p α w : Scalar} {L k M : ℝ} {o : V}
    (cw : HasCompactSupport w) (sw : ContDiff ℝ ∞ w)
    (region : ∀ x ∈ tsupport w, let r := cartLength (x-o); let h := k*r; let s := L-h
      let A := tokamakPrincipalMatrix B p α
      0 < r ∧ 0 ≤ h ∧ 1 ≤ s ∧ h ≤ s ∧ M*r ≤ 1/128 ∧
      ContinuousAt A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*r) M) :
    let K := radialKappa L k o
    let φ := radialPhase L k o
    let u := fun x => Real.exp (-φ x)*w x
    (∫ x, hessianLayer (K x) (φ x) u x) ≤
      192*(∫ x, (Real.exp (φ x)*physicalPrincipal B p α u x)^2) +
      69960*((∫ x, zeroEnergy L k o w x)+(∫ x, gradEnergy k o w x)) := by
  intro K φ u
  let A := tokamakPrincipalMatrix B p α
  let J := fun x => hessianLayer (K x) (φ x) u x
  let P := fun x => Real.exp (φ x)*physicalPrincipal B p α u x
  let F := fun x => K x*(Real.exp (φ x)*tokamakLaplacian u x)
  have sect : ∀ x ∈ tsupport w, let r := cartLength (x-o)
      0 < r ∧ 0 ≤ k*r ∧ 1 ≤ L-k*r ∧ k*r ≤ L-k*r := by
    intro x hx
    obtain ⟨r,h,s,cap,_⟩ := region x hx
    exact ⟨r,h,s,cap⟩
  have sf {x} (hx : x∈tsupport w) : ContDiffAt ℝ ∞ φ x := radial_phase_smooth _ _ _ _ (sect x hx).1
  have su : ContDiff ℝ ∞ u := weight_smooth_product sw fun _ hx => (sf hx).neg.exp
  have w0 {x : V} (hx : x∉tsupport w) := not_mem_tsupport_iff_eventuallyEq.mp hx
  have u0 {x : V} (hx : x∉tsupport w) : u =ᶠ[𝓝 x] 0 := (w0 hx).mono fun y hy => by simp [u,hy]
  have zero {x} (hx : x∉tsupport w) : J x=0 ∧ P x=0 ∧ F x=0 := by
    have d (i j : Fin 3) : second i j u x=0 := (partial_germ_zero (partial_germ_zero (u0 hx) j) i).self_of_nhds
    simp [J,P,F,hessianLayer,physical_matrix B p α su,← trace_of_smooth su,d]
  have point (x : V) : (F x)^2 ≤ 4*(P x)^2+(18/16384)*J x := by
    by_cases hx : x∈tsupport w
    · obtain ⟨hr,hn,hs,cap,small,_,ctrl⟩ := region x hx
      let s := L-k*cartLength (x-o)
      change 1 ≤ s at hs
      have ss : s ≤ s^2 := by nlinarith only [hs,sq_nonneg (s-1)]
      have k2 : (K x)^2 ≤ 2 := by
        change (Real.sqrt (1+k*cartLength (x-o))/s)^2 ≤ 2
        rw [div_pow,Real.sq_sqrt (by linarith),div_le_iff₀ (sq_pos_of_pos (by linarith only [hs] : 0 < s))]
        change k*cartLength (x-o) ≤ s at cap
        change 1 ≤ s at hs
        linarith
      have e := weighted_matrix_error su (K x) (φ x) ctrl small
      simp only [mul_sub] at e
      change (K x*P x-F x)^2 ≤ (9/16384)*J x at e
      have p := mul_le_mul_of_nonneg_right k2 (sq_nonneg (P x))
      nlinarith only [e,p,sq_nonneg (2*(K x*P x)-F x)]
    · obtain ⟨j,p,f⟩ := zero hx
      simp [j,p,f]
  have dc (i j : Fin 3) (x : V) : ContinuousAt (second i j u) x := (smooth_d (smooth_d su.contDiffAt j) i).continuousAt
  have pint : Integrable (fun x => (P x)^2) := by
    apply integr_near cw _ (fun _ hx => by simp [(zero hx).2.1])
    intro x hx
    obtain ⟨_,_,_,_,_,ac,_⟩ := region x hx
    have mat (i j : Fin 3) : ContinuousAt (fun y => A y i j) x :=
      (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp ac)
    have rep : physicalPrincipal B p α u = fun y => ∑ i, ∑ j, A y i j * second i j u y :=
      funext (physical_matrix B p α su)
    change ContinuousAt (fun x => (Real.exp (φ x)*physicalPrincipal B p α u x)^2) x
    rw [rep]
    exact ((sf hx).exp.continuousAt.mul (sum_cont fun i => sum_cont fun j => (mat i j).mul (dc i j x))).pow 2
  have jint : Integrable J := by
    apply integr_near cw _ (fun _ hx => (zero hx).1)
    intro x hx
    obtain ⟨r,h,s,_⟩ := sect x hx
    have sk : ContDiffAt ℝ ∞ K x := radial_kappa_smooth r (by linarith) (by linarith)
    exact sum_cont fun i => sum_cont fun j => (sk.continuousAt.mul ((sf hx).exp.continuousAt.mul (dc i j x))).pow 2
  have ib := integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg (F x))
    ((pint.const_mul 4).add (jint.const_mul (18/16384))) (Filter.Eventually.of_forall point)
  change (∫ x, (F x)^2) ≤ ∫ x, 4*(P x)^2+(18/16384)*J x at ib
  rw [integral_add (pint.const_mul 4) (jint.const_mul (18/16384)),integral_const_mul,integral_const_mul] at ib
  have flat := raw_hessian_weighted_trace cw sw sect
  let E := (∫ x, zeroEnergy L k o w x)+(∫ x, gradEnergy k o w x)
  change (∫ x, J x) ≤ 24*(∫ x, (F x)^2)+34980*E at flat
  change (∫ x, J x) ≤ 192*(∫ x, (P x)^2)+69960*E
  have jp : ∀ x, 0 ≤ J x := fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have jpn : 0 ≤ ∫ x, J x := integral_nonneg jp
  linarith only [flat,ib,jpn]

open private rellich_smooth matrixAction away from QSR.TokamakRellich
open private high_continuous from QSR.TokamakHighEnergy

private theorem mass_gradient_scale {L k : ℝ} {o x : V} {w : Scalar}
    (hr : 0 < cartLength (x-o)) (hi : 84 ≤ k*cartLength (x-o))
    (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o)) :
    let Z := zeroEnergy L k o w x
    let G := gradEnergy k o w x
    let D := highDensity L k o w x
    0 ≤ Z ∧ 0 ≤ G ∧ Z+G ≤ 4*D := by
  let r := cartLength (x-o)
  let h := k*r
  let s := L-h
  let X := (cartLength (grad w x)/r)^2
  let Y := ((s/r^2)*w x)^2
  change 84 ≤ h at hi
  have gl := (radial_weight_data L k o x hr (by linarith : 0 ≤ h) cap).1
  change cartLength (grad (radialPhase L k o) x) = s/r at gl
  have z : zeroEnergy L k o w x = (1+h)*Y := by
    change (1+h)/r^2*(_ ⬝ᵥ _)*(w x)^2 = _
    rw [← len_sq,gl]
    dsimp [Y]; ring
  have g : gradEnergy k o w x = (1+h)*X := by
    change (1+h)/r^2*(_ ⬝ᵥ _) = _
    rw [← len_sq]
    dsimp [X]; ring
  change 0 ≤ zeroEnergy L k o w x ∧ 0 ≤ gradEnergy k o w x ∧ _ ≤ 4*(h/2*(X+Y))
  rw [z,g]
  have xn : 0 ≤ X := sq_nonneg _
  have yn : 0 ≤ Y := sq_nonneg _
  refine ⟨mul_nonneg (by linarith) yn,mul_nonneg (by linarith) xn,?_⟩
  nlinarith only [mul_nonneg (show 0 ≤ h-1 by linarith) (add_nonneg xn yn)]

/-- The hypotheses coincide with the existing physical high-energy theorem. The
right side contains only the genuine physical nondivergence residual. The lower
energies are retained in the conclusion, ready for the raw first-order estimate. -/
theorem high_physical_raw_hessian {B : Field} {p α w : Scalar} {L k M : ℝ} {o : V}
    (cw : HasCompactSupport w) (sw : ContDiff ℝ ∞ w)
    (data : ∀ x ∈ tsupport w, let r := cartLength (x-o); let h := k*r; let s := L-h
      let A := tokamakPrincipalMatrix B p α
      0 < r ∧ 84 ≤ h ∧ h ≤ s ∧ 128*M*r*s ≤ h ∧ M*r ≤ 1/4 ∧
      ContDiffAt ℝ ∞ A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*r) M) :
    let K := radialKappa L k o
    let φ := radialPhase L k o
    let u := fun x => Real.exp (-φ x)*w x
    let X := ∫ x, (Real.exp (φ x)*physicalPrincipal B p α u x)^2
    ((∫ x, zeroEnergy L k o w x)+(∫ x, gradEnergy k o w x)) ≤ 24*X ∧
      (∫ x, hessianLayer (K x) (φ x) u x) ≤ 1679232*X := by
  intro K φ u X
  let A := tokamakPrincipalMatrix B p α
  let b := flux A φ
  let q := energy A φ
  let S := symPart A q w
  let T := skewPart b w
  let D := highDensity L k o w
  let Z := zeroEnergy L k o w
  let G := gradEnergy k o w
  have d0 {x} (hx : x∉tsupport w) : D x=0 ∧ Z x=0 ∧ G x=0 := by
    have wz := not_mem_tsupport_iff_eventuallyEq.mp hx
    have gz : grad w x=0 := funext fun i => (partial_germ_zero wz i).self_of_nhds
    simp [D,Z,G,highDensity,zeroEnergy,gradEnergy,gz,wz.self_of_nhds,cartLength]
  have bounds (x : V) : 0 ≤ Z x ∧ 0 ≤ G x ∧ Z x+G x ≤ 4*D x := by
    by_cases hx : x∈tsupport w
    · obtain ⟨r,h,c,_⟩ := data x hx
      exact mass_gradient_scale r h c
    obtain ⟨d,z,g⟩ := d0 hx
    simp [z,g,d]
  have di : Integrable D := integr_near cw (fun x hx => high_continuous sw.contDiffAt (data x hx).1) (fun _ hx => (d0 hx).1)
  have safe : Integrable (fun x => (S x)^2/2+(T x)^2+D x) := by
    apply integr_near cw
    · intro x hx
      obtain ⟨hr,_,_,_,_,sa,_⟩ := data x hx
      have gf : ContDiffAt ℝ ∞ (grad φ) x := grad_smooth (radial_phase_smooth L k o x hr)
      have sb : ContDiffAt ℝ ∞ b x := (matrixAction.contDiff.contDiffAt.comp x sa).clm_apply gf
      have sq : ContDiffAt ℝ ∞ q x := (dotCLM.contDiff.contDiffAt.comp x gf).clm_apply sb
      obtain ⟨_,ss,st⟩ := rellich_smooth sa sb sq (contDiffAt_const (c := (0:ℝ))) (sw.contDiffAt (x:=x))
      exact (((ss.continuousAt.pow 2).div_const 2).add (st.continuousAt.pow 2)).add (high_continuous sw.contDiffAt hr)
    · intro x hx
      have gone := away (A:=A) (b:=b) (q:=q) (m:=fun _ => 0) hx
      have ss : S x=0 := gone.2.1.self_of_nhds
      have tt : T x=0 := gone.2.2.1.self_of_nhds
      simp [ss,tt,(d0 hx).1]
  have comparison := integral_mono di safe (fun x => show D x ≤ (S x)^2/2+(T x)^2+D x by linarith only [sq_nonneg (S x),sq_nonneg (T x)])
  have high := physical_high_energy cw sw data
  change (∫ x, (S x)^2/2+(T x)^2+D x)-(∫ x, D x)/4 ≤ 2*X at high
  have residual : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  have db : (∫ x, D x) ≤ 3*X := by linarith only [comparison,high,residual]
  have bound (f : Scalar) (pos : ∀ x, 0 ≤ f x) (le : ∀ x, f x ≤ 4*D x) : (∫ x, f x) ≤ 4*∫ x, D x := by
    simpa only [integral_const_mul] using integral_mono_of_nonneg (Filter.Eventually.of_forall pos) (di.const_mul 4)
      (Filter.Eventually.of_forall le)
  have zb := bound Z (fun x => (bounds x).1) (fun x => by linarith only [(bounds x).2.1,(bounds x).2.2])
  have gb := bound G (fun x => (bounds x).2.1) (fun x => by linarith only [(bounds x).1,(bounds x).2.2])
  have lower : (∫ x, Z x)+(∫ x, G x) ≤ 24*X := by linarith only [db,zb,gb]
  have hess := @raw_hessian_physical_trace B p α w L k M o cw sw (fun x hx => by
    obtain ⟨r,hi,cap,absorb,_,sa,ctrl⟩ := data x hx
    let s := L-k*cartLength (x-o)
    have sp : 0 < s := by dsimp [s]; linarith only [cap,hi]
    have little : 128*(M*cartLength (x-o)) ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_right sp).mp
      change _ ≤ 1*s
      change 128*M*cartLength (x-o)*s ≤ _ at absorb
      change k*cartLength (x-o) ≤ s at cap
      linarith only [absorb,cap]
    exact ⟨r,by linarith only [hi],by linarith only [hi,cap],cap,by linarith only [little],sa.continuousAt,ctrl⟩)
  change (∫ x, hessianLayer (K x) (φ x) u x) ≤ 192*X+69960*((∫ x, Z x)+(∫ x, G x)) at hess
  exact ⟨lower,by linarith only [lower,hess]⟩

/-- All three layers differentiate the input f. The matrix, radius and phase
are exactly those of the physical high-energy theorem. -/
theorem high_unshifted_raw_layers {B : Field} {p α f : Scalar} {L a M : ℝ} {o : V}
    (cf : HasCompactSupport f) (sf : ContDiff ℝ ∞ f)
    (data : ∀ x ∈ tsupport f, let r := cartLength (x-o); let h := (a*L)*r; let s := L-h
      let A := tokamakPrincipalMatrix B p α
      0 < r ∧ 84 ≤ h ∧ h ≤ s ∧ 128*M*r*s ≤ h ∧ M*r ≤ 1/4 ∧
      ContDiffAt ℝ ∞ A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*r) M) :
    let φ := radialPhase L (a*L) o
    let s := fun x => L-(a*L)*cartLength (x-o)
    rawThreeEnergy a L o s φ f ≤ 1679304*(∫ x, (Real.exp (φ x)*physicalPrincipal B p α f x)^2) := by
  intro φ s
  let k := a*L
  let K := radialKappa L k o
  let w := fun x => Real.exp (φ x)*f x
  let r := fun x => cartLength (x-o)
  let g := fun x => Real.sqrt (1+k*r x)
  let m := fun x => ((s x*g x/r x^2)*(Real.exp (φ x)*f x))^2
  let d := fun x => ∑ i, ((g x/r x)*(Real.exp (φ x)*cartesianPartial i f x))^2
  let Z := zeroEnergy L k o w
  let G := gradEnergy k o w
  let X := ∫ x, (Real.exp (φ x)*physicalPrincipal B p α f x)^2
  have sph {x} (hx : x∈tsupport f) : ContDiffAt ℝ ∞ φ x := radial_phase_smooth _ _ _ _ (data x hx).1
  have sw : ContDiff ℝ ∞ w := weight_smooth_product sf fun _ hx => (sph hx).exp
  have sup : tsupport w ⊆ tsupport f := tsupport_mul_subset_right
  have inv : (fun y => Real.exp (-φ y)*w y) = f := by
    funext x; simp [w,Real.exp_neg,← mul_assoc]
  have high := @high_physical_raw_hessian B p α w L k M o cf.mul_left sw (fun x hx => data x (sup hx))
  dsimp only at high
  rw [inv] at high
  change (∫ x, Z x)+(∫ x, G x) ≤ 24*X ∧ (∫ x, hessianLayer (K x) (φ x) f x) ≤ 1679232*X at high
  have off {x} (hx : x∉tsupport f) : m x=0 ∧ d x=0 ∧ Z x=0 ∧ G x=0 := by
    have fz := not_mem_tsupport_iff_eventuallyEq.mp hx
    have wz := not_mem_tsupport_iff_eventuallyEq.mp (fun h => hx (sup h))
    have gz : grad w x=0 := funext fun i => (partial_germ_zero wz i).self_of_nhds
    have dz (i : Fin 3) : cartesianPartial i f x=0 := (partial_germ_zero fz i).self_of_nhds
    simp [m,d,Z,G,zeroEnergy,gradEnergy,fz.self_of_nhds,wz.self_of_nhds,dz,gz]
  have lower (x : V) : m x=Z x ∧ d x ≤ 2*(Z x+G x) ∧ 0 ≤ G x := by
    by_cases hx : x∈tsupport f
    · obtain ⟨rr,hi,cap,_⟩ := data x hx
      have hn : 0 ≤ k*r x := by change 84 ≤ k*r x at hi; linarith
      have gs : (g x)^2=1+k*r x := Real.sq_sqrt (by linarith)
      have gl := (radial_weight_data L k o x rr hn cap).1
      have zz : m x=Z x := by
        change ((s x*g x/r x^2)*w x)^2 = (1+k*r x)/r x^2*(_ ⬝ᵥ _)*(w x)^2
        rw [← len_sq,gl]
        change _ = (1+k*r x)/r x^2*(s x/r x)^2*(w x)^2
        simp only [mul_pow,div_pow,gs]; ring
      let μ := (1+k*r x)/r x^2
      have mu : 0 ≤ μ := div_nonneg (by linarith) (sq_nonneg _)
      have lin (i : Fin 3) : grad w x i = Real.exp (φ x)*grad f x i+w x*grad φ x i := by
        have dp := (sph hx).differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
        have df := sf.contDiffAt.differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞) (x:=x)
        simp only [w,grad,fderiv_mul dp.exp df,dp.hasFDerivAt.exp.fderiv,ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply,smul_eq_mul]; ring
      have each (i : Fin 3) : (Real.exp (φ x)*grad f x i)^2 ≤ 2*(grad w x i)^2 + 2*((grad φ x i)^2*(w x)^2) := by
        rw [lin]
        nlinarith only [sq_nonneg (Real.exp (φ x)*grad f x i+2*w x*grad φ x i)]
      have all := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) fun i _ => each i) mu
      have dd : d x ≤ 2*(Z x+G x) := by
        change (∑ i, ((g x/r x)*(Real.exp (φ x)*grad f x i))^2) ≤
          2*(μ*(grad φ x⬝ᵥgrad φ x)*(w x)^2+μ*(grad w x⬝ᵥgrad w x))
        simp only [mul_pow,div_pow,gs,← Finset.mul_sum]
        dsimp only [μ] at all ⊢
        simp only [Fin.sum_univ_three,dotProduct] at all ⊢
        linarith only [all]
      have gn : 0 ≤ G x := by change 0 ≤ μ*(grad w x⬝ᵥgrad w x); rw [← len_sq]; positivity
      exact ⟨zz,dd,gn⟩
    obtain ⟨mz,dz,zz,gz⟩ := off hx
    simp [mz,dz,zz,gz]
  have zi : Integrable Z := by
    apply integr_near cf _ (fun _ hx => (off hx).2.2.1)
    intro x hx
    have gradφ := grad_smooth (sph hx)
    exact (((mu_smooth (k:=k) (data x hx).1).mul ((dotCLM.contDiff.contDiffAt.comp x gradφ).clm_apply gradφ)).mul
      (sw.contDiffAt.pow 2)).continuousAt
  have gi : Integrable G := by
    apply integr_near cf _ (fun _ hx => (off hx).2.2.2)
    intro x hx
    have gw := grad_smooth (sw.contDiffAt (x:=x))
    exact ((mu_smooth (k:=k) (data x hx).1).mul ((dotCLM.contDiff.contDiffAt.comp x gw).clm_apply gw)).continuousAt
  have ug : Integrable (fun x => Z x+G x) := zi.add gi
  have cc := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => show 0 ≤ d x from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)) (ug.const_mul 2) (Filter.Eventually.of_forall fun x => (lower x).2.1)
  change (∫ x, d x) ≤ ∫ x, 2*(Z x+G x) at cc
  rw [integral_const_mul,integral_add zi gi] at cc
  have mm : m=Z := funext fun x => (lower x).1
  change (∫ x, m x)+(∫ x, d x)+(∫ x, hessianLayer (K x) (φ x) f x) ≤ 1679304*X
  rw [mm]
  have gp : 0 ≤ ∫ x, G x := integral_nonneg fun x => (lower x).2.2
  linarith only [high.1,high.2,gp,cc]

/-- The correction α, the coefficient constant and a single physical ball are
chosen before L and the test, directly from the original equilibrium. -/
theorem strongQS_axis_high_unshifted_layers {Ω : Set V} {B v : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ v) :
    ∃ α : Scalar, ∀ o ∈ closure Ω, grad ψ o=0 →
      ∃ M C₄ : ℝ, 0 < M ∧ 0 < C₄ ∧ ∀ a : ℝ, 128*M+1 ≤ a →
        ∃ R > 0, R ≤ 1/(2*a) ∧
        (∀ x, cartLength (x-o)<R → x∈Ω ∧ TokamakFourthOrderBounds B p α x C₄) ∧
        ∀ L > 0, ∀ f : Scalar, HasCompactSupport f → ContDiff ℝ ∞ f →
          (∀ x ∈ tsupport f, cartLength (x-o)<R ∧ 84 ≤ (a*L)*cartLength (x-o)) →
          let φ := radialPhase L (a*L) o
          let s := fun x => L-(a*L)*cartLength (x-o)
          rawThreeEnergy a L o s φ f ≤ 1679304*(∫ x, (Real.exp (φ x)*physicalPrincipal B p α f x)^2) := by
  obtain ⟨α,ax⟩ := strongQS_axis_weight_ball ho he hq
  refine ⟨α,?_⟩
  intro o oh oz
  obtain ⟨M,C₄,mp,cp,rad⟩ := ax o oh oz
  refine ⟨M,C₄,mp,cp,?_⟩
  intro a large
  obtain ⟨R,rp,cap,ball⟩ := rad a large
  refine ⟨R,rp,cap,fun x hx => ⟨(ball x hx).1,(ball x hx).2.1⟩,?_⟩
  intro L lp f cf sf test
  apply high_unshifted_raw_layers (M:=M) cf sf
  intro x hx
  obtain ⟨inside,hi⟩ := test x hx
  obtain ⟨_,_,sa,ctrl,small,params⟩ := ball x inside
  obtain ⟨_,cap,budget⟩ := params L lp
  have rr : 0 < cartLength (x-o) := by
    by_contra! bad
    have z := le_antisymm bad (Real.sqrt_nonneg _)
    rw [z,mul_zero] at hi
    norm_num at hi
  exact ⟨rr,hi,cap,budget,small,sa,ctrl⟩

#print axioms raw_hessian_weighted_trace
#print axioms raw_hessian_physical_trace
#print axioms high_physical_raw_hessian
#print axioms high_unshifted_raw_layers
#print axioms strongQS_axis_high_unshifted_layers
open T1ProductAssembly T1TwoSectorGluing T1LowSectorAdapter T1SecondOrderNorms
open private layer_nonnegative from QSR.Release2.base.t1_low_sector_adapter
open private length_cont from QSR.TokamakRadialPhase

private theorem scale_sq {n s t : ℝ} (nn : 0≤n) (cmp : n≤2*s) : (n*t)^2≤4*(s*t)^2 := by
  have p := pow_le_pow_left₀ nn cmp 2
  have b := mul_le_mul_of_nonneg_right p (sq_nonneg t)
  nlinarith only [b]

private theorem compare_frequency {a L τ R : ℝ} {o : V} {f : Scalar}
    (test : TokamakPuncturedTest o R f) (tp : 0<τ)
    (bands : ∀ x∈tsupport f, let s := L-(a*L)*radius o x; 0<s ∧ τ≤2*s ∧ s≤2*τ) :
    let s := fun x => L-(a*L)*radius o x
    let φ := radialPhase L (a*L) o
    let Λ := fun x => logProfile L (a*L) (clock o x)
    rawThreeEnergy a L o (fun _=>τ) Λ f ≤ 4*rawThreeEnergy a L o s φ f := by
  intro s φ Λ
  let r := radius o
  let g := fun x => Real.sqrt (1+(a*L)*r x)
  let m := fun (n h : Scalar) x => ((n x*g x/r x^2)*(Real.exp (h x)*f x))^2
  let d := fun (h : Scalar) x => ∑ i, ((g x/r x)*(Real.exp (h x)*cartesianPartial i f x))^2
  let e := fun (n h : Scalar) x => hessianLayer (g x/n x) (h x) f x
  let T : Scalar := fun _=>τ
  have gone (x : V) (hx : x∉tsupport f) (n h : Scalar) : m n h x=0 ∧ d h x=0 ∧ e n h x=0 := by
    have z := not_mem_tsupport_iff_eventuallyEq.mp hx
    have z1 (i : Fin 3) := (partial_germ_zero z i).self_of_nhds
    have z2 (i j : Fin 3) := (partial_germ_zero (partial_germ_zero z j) i).self_of_nhds
    simp [m,d,e,hessianLayer,z.self_of_nhds,z1,z2]
  have gc : Continuous g := (continuous_const.add (continuous_const.mul (length_cont o))).sqrt
  have sc : Continuous s := continuous_const.sub (continuous_const.mul (length_cont o))
  have integr : Integrable (m s φ) ∧ Integrable (e s φ) := by
    constructor
    · apply integr_near test.2.1 _ (fun x hx => (gone x hx s φ).1)
      intro x hx
      have rr := (test.2.2 hx).1
      have pφ := radial_phase_smooth L (a*L) o x rr
      exact (((sc.continuousAt.mul gc.continuousAt).div ((length_cont o).continuousAt.pow 2) (pow_ne_zero _ rr.ne')).mul
        (pφ.exp.continuousAt.mul test.1.continuous.continuousAt)).pow 2
    · apply integr_near test.2.1 _ (fun x hx => (gone x hx s φ).2.2)
      intro x hx
      have pφ := radial_phase_smooth L (a*L) o x (test.2.2 hx).1
      have ck := gc.continuousAt.div sc.continuousAt (bands x hx).1.ne'
      exact sum_cont fun i => sum_cont fun j => (ck.mul (pφ.exp.continuousAt.mul
        (smooth_d (smooth_d test.1.contDiffAt j) i).continuousAt)).pow 2
  have point (x : V) : m T Λ x≤4*m s φ x ∧ d Λ x=d φ x ∧ e T Λ x≤4*e s φ x := by
    by_cases hx : x∈tsupport f
    · obtain ⟨sp,lo,hi⟩ := bands x hx
      change 0<s x at sp
      change τ≤2*s x at lo
      change s x≤2*τ at hi
      have pr : Λ x=φ x := by
        dsimp [Λ,φ,logProfile,clock,radius,radialPhase]
        rw [neg_neg,Real.exp_log (test.2.2 hx).1]; ring
      have μ (h : Scalar) : m T h x≤4*m s h x := by
        convert scale_sq (t:=g x/r x^2*(Real.exp (h x)*f x)) tp.le lo using 1 <;> dsimp [m,T] <;> ring
      have inv : τ⁻¹≤2*(s x)⁻¹ := by
        rw [← one_div,← div_eq_mul_inv]
        exact (div_le_div_iff₀ tp sp).2 (by linarith only [hi])
      refine ⟨by simpa only [m,pr] using μ φ,by simp only [d,pr],?_⟩
      simp only [e,pr,hessianLayer,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      convert scale_sq (t:=g x*(Real.exp (φ x)*second i j f x)) (inv_nonneg.mpr tp.le) inv using 1 <;> dsimp [T] <;> ring
    · obtain ⟨m0,d0,e0⟩ := gone x hx T Λ
      obtain ⟨m1,d1,e1⟩ := gone x hx s φ
      simp [m0,m1,d0,d1,e0,e1]
  have mb := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => show 0≤m T Λ x from sq_nonneg _))
    (integr.1.const_mul 4) (Filter.Eventually.of_forall fun x => (point x).1)
  have hb := integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => show 0≤e T Λ x from
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (integr.2.const_mul 4) (Filter.Eventually.of_forall fun x => (point x).2.2)
  simp only [integral_const_mul] at mb hb
  have grad : d Λ=d φ := funext fun x => (point x).2.1
  have dp : 0 ≤ ∫ x, d φ x := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∫ x, m T Λ x)+(∫ x, d Λ x)+(∫ x, e T Λ x) ≤
    4*((∫ x, m s φ x)+(∫ x, d φ x)+(∫ x, e s φ x))
  rw [grad]; linarith only [mb,hb,dp]

/-- The exact Fréchet/eLpNorm interface consumed by the two-sector gluing
theorem. The threshold H₀ may be chosen after the constants of both sectors. -/
theorem high_sector_of_physical_ball {B : Field} {p α : Scalar} {o : V} {N : ℕ} {a R M H₀ : ℝ}
    (num : 3≤N) (ap : 0<a) (cap : (a*((N:ℝ)+1/4))*R≤(N:ℝ)/4) (start : 84≤H₀)
    (matrix : ∀ x, radius o x<R → let A := tokamakPrincipalMatrix B p α; let r := radius o x
      let h := (a*((N:ℝ)+1/4))*r
      ContDiffAt ℝ ∞ A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*r) M ∧
      M*r≤1/4 ∧ 128*M*r*(((N:ℝ)+1/4)-h)≤h) :
    SectorEstimate (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)) o R N 7800
      (logProfile ((N:ℝ)+1/4) (a*((N:ℝ)+1/4))) {x | H₀≤(a*((N:ℝ)+1/4))*radius o x} := by
  intro f test sector j
  let τ : ℝ := N
  let L := τ+1/4
  let s := fun x => L-(a*L)*radius o x
  let φ := radialPhase L (a*L) o
  let Λ := fun x => logProfile L (a*L) (clock o x)
  let P := physicalPrincipal B p α
  have number : (3:ℝ)≤τ := by dsimp [τ]; exact_mod_cast num
  have tp : 0<τ := by linarith
  have lp : 0<L := by dsimp [L]; linarith
  have pnum := mul_pos ap lp
  have param (x : V) (hx : x∈tsupport f) :
      let h := (a*L)*radius o x
      84≤h ∧ h≤s x ∧ 0<s x ∧ τ≤2*s x ∧ s x≤2*τ := by
    have high : H₀≤(a*L)*radius o x := sector hx
    have b := (mul_le_mul_of_nonneg_left (test.2.2 hx).2.le pnum.le).trans cap
    change (a*L)*radius o x≤τ/4 at b
    let h := (a*L)*radius o x
    change H₀ ≤ h at high
    change h ≤ τ/4 at b
    change 84 ≤ h ∧ h ≤ τ+1/4-h ∧ 0 < τ+1/4-h ∧ τ ≤ 2*(τ+1/4-h) ∧ τ+1/4-h ≤ 2*τ
    exact ⟨by linarith only [high,start],by linarith only [b,tp],by linarith only [b,tp],
      by linarith only [b,tp],by linarith only [high,start,tp]⟩
  have en := @high_unshifted_raw_layers B p α f L a M o test.2.1 test.1 (fun x hx => by
    obtain ⟨sa,ctrl,small,budget⟩ := matrix x (test.2.2 hx).2
    exact ⟨(test.2.2 hx).1,(param x hx).1,(param x hx).2.1,budget,small,sa,ctrl⟩)
  have cmp := @compare_frequency a L τ R o f test tp fun x hx => (param x hx).2.2
  have near (x : V) (hx : x∈tsupport f) : ContinuousAt (P f) x := by
    change ContinuousAt (physicalPrincipal B p α f) x
    rw [show physicalPrincipal B p α f = _ from funext (physical_matrix B p α test.1)]
    apply sum_cont
    intro i
    apply sum_cont
    intro j
    have sa := (matrix x (test.2.2 hx).2).1.continuousAt
    exact (((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp sa)).mul
      (smooth_d (smooth_d test.1.contDiffAt j) i).continuousAt)
  have off (x : V) (hx : x∉tsupport f) : P f x=0 := by
    have z := not_mem_tsupport_iff_eventuallyEq.mp hx
    have zz (i j : Fin 3) := (partial_germ_zero (partial_germ_zero z j) i).self_of_nhds
    simp [P,physical_matrix B p α test.1,second,zz]
  have eq (x : V) : Real.exp (φ x)*P f x=Real.exp (Λ x)*P f x := by
    by_cases hx : x∈tsupport f
    · dsimp only [φ,Λ,logProfile,clock,radius,radialPhase]
      rw [neg_neg,Real.exp_log (test.2.2 hx).1]; congr 2; ring
    simp [off x hx]
  change rawThreeEnergy a L o s φ f ≤ 1679304*(∫ x, (Real.exp (φ x)*P f x)^2) at en
  simp_rw [eq] at en
  change rawThreeEnergy a L o (fun _ => τ) Λ f ≤ 4*rawThreeEnergy a L o s φ f at cmp
  rw [raw_energy_eq_layers test] at cmp
  have un := layer_nonnegative a L τ o f
  have single : layerIntegral a L τ o f j ≤ layerIntegral a L τ o f 0+layerIntegral a L τ o f 1+
      layerIntegral a L τ o f 2 := by
    have cases : j=0 ∨ j=1 ∨ j=2 := by omega
    obtain h | h | h := cases <;> rw [h] <;> linarith only [un 0,un 1,un 2]
  have smooth := (log_profile_derivatives L (a*L)).1
  have h2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp smooth).2).2.continuous
  rw [show (7800:ℝ)=3*2600 by norm_num]
  apply secondOrderEstimate_of_coordinate_energy_for_test (D:=P) (τ:=τ) (C:=2600) (by norm_num) smooth.continuous h2 test j near off
  change layerIntegral a L τ o f j ≤ 2600^2*(∫ x, (Real.exp (Λ x)*P f x)^2)
  have pn : 0≤∫ x, (Real.exp (Λ x)*P f x)^2 := integral_nonneg fun _ => sq_nonneg _
  linarith only [en,cmp,single,pn]

#print axioms high_sector_of_physical_ball
end T1HighHessian
