import QSR.Release2.base.t1_flat_mass
import QSR.Release2.base.t1_radial_hessian

/-! Three raw Cartesian layers for the unshifted scalar model, with no mass
assumption. The right side is the genuine Euclidean Laplacian of the input. -/
noncomputable section
namespace T1FlatModelLayers
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy QSR.TokamakScalarCommutator
open T1FlatGradient T1RadialHessian T1PhysicalMode MeasureTheory Filter Set Matrix
open scoped Topology ContDiff
open private weight_smooth_product partial_germ_zero from QSR.TokamakHessianEnergy
open private integrate_near_test from QSR.TokamakRellich
open private length_cont from QSR.TokamakRadialPhase
open private len_sq from QSR.TokamakRellichPerturbation
open private grad_smooth div_gradient_laplacian from QSR.Release2.base.t1_flat_gradient
open private mu_smooth smooth_d from QSR.Release2.base.t1_radial_hessian

private theorem integrable_test {f g : Scalar} (cg : HasCompactSupport g)
    (near : ∀ x∈tsupport g, ContinuousAt f x) (off : ∀ x∉tsupport g, f x=0) : Integrable f := by
  apply integrate_near_test cg near
  intro x hx
  filter_upwards [(isClosed_tsupport (f:=g)).isOpen_compl.mem_nhds hx] with y hy using off y hy

private theorem gradient_zero {u : Scalar} {x : V} (z : u =ᶠ[𝓝 x] 0) : grad u x = 0 :=
  funext fun i => (partial_germ_zero z i).self_of_nhds

private theorem lap_zero {u : Scalar} {x : V} (z : u =ᶠ[𝓝 x] 0) : tokamakLaplacian u x = 0 := by
  simp [tokamakLaplacian,z.fderiv.fderiv_eq (𝕜:=ℝ)]

private theorem model_phase_at (N : ℕ) (A : ℝ) {o x : V} (r : 0 < cartLength (x-o)) :
    phase false (N+1) A (-Real.log (cartLength (x-o))) = radialPhase ((N:ℝ)+1/4) A o x := by
  rw [phase_model]
  simp only [logProfile,neg_neg,Real.exp_log r,radialPhase]
  ring

/-- Kinetic energy of the original derivative, after multiplying by the
physical exponential. -/
def originalGradient (L A : ℝ) (o : V) (u : Scalar) (x : V) : ℝ :=
  radialSum 1 A o x*(Real.exp (radialPhase L A o x))^2*(grad u x ⬝ᵥ grad u x)

/-- Density for the original function. On punctured tests this is exactly
`(1+h)*s²/r⁴ * (exp(φ)*u)²`, including the compact zero region. -/
def originalMass (L A : ℝ) (o : V) (u : Scalar) (x : V) : ℝ :=
  let r := cartLength (x-o)
  (1+A*r)*(L-A*r)^2*(Real.exp (radialPhase L A o x)*u x)^2/r^4

private theorem physical_mass_density {L A : ℝ} {o x : V} (u : Scalar) (hr : 0<cartLength (x-o))
    (hh : 0 ≤ A*cartLength (x-o)) (cap : A*cartLength (x-o) ≤ L-A*cartLength (x-o)) :
    zeroEnergy L A o (fun y => Real.exp (radialPhase L A o y)*u y) x = originalMass L A o u x := by
  have g := (radial_weight_data L A o x hr hh cap).1
  unfold zeroEnergy originalMass radialSum
  rw [← len_sq,g]
  ring

private theorem physical_slope_sector {N : ℕ} (num : 3 ≤ N) {A R : ℝ} (amp : 0 ≤ A)
    (cap : A*R ≤ (N:ℝ)/4) {o : V} {u : Scalar} (test : TokamakPuncturedTest o R u) {x : V}
    (hx : x∈tsupport u) : let r := cartLength (x-o)
      0<r ∧ 0≤A*r ∧ 1≤((N:ℝ)+1/4)-A*r ∧ A*r ≤ ((N:ℝ)+1/4)-A*r := by
  obtain ⟨hr,ltR⟩ := test.2.2 hx
  have small := (mul_le_mul_of_nonneg_left ltR.le amp).trans cap
  have three : (3:ℝ) ≤ N := by exact_mod_cast num
  exact ⟨hr,mul_nonneg amp hr.le,by linarith,by linarith⟩

/-- Removing the physical density shift increases the spectral slope from
`s` to `s+1`; it therefore costs exactly the existing factor 16. -/
theorem unshifted_mass {N : ℕ} (num : 3 ≤ N) {A R : ℝ} (amp : 0 ≤ A) (rp : 0<R)
    (cap : A*R ≤ (N:ℝ)/4) {u : Scalar} {o : V} (test : TokamakPuncturedTest o R u) :
    let L := (N:ℝ)+1/4
    (∫ x, originalMass L A o u x) ≤ 16*(∫ x, (Real.exp (radialPhase L A o x)*tokamakLaplacian u x)^2) := by
  intro L
  let r := fun x : V => cartLength (x-o)
  let t := fun x : V => -Real.log (r x)
  let φ := radialPhase L A o
  let W := fun x => Real.exp (φ x)*u x
  let S := fun x => (1+A*r x)*(L-A*r x+1)^2*(W x)^2/(16*(r x)^4)
  have sc {x : V} (hx : x∈tsupport u) := physical_slope_sector num amp cap test hx
  have rc : Continuous r := length_cont o
  have si : Integrable S := by
    apply integrable_test test.2.1
    · intro x hx
      have hr : 0<r x := (sc hx).1
      have d := rc.continuousAt (x:=x)
      have h : ContinuousAt (fun y => A*r y) x := continuousAt_const.mul d
      have w : ContinuousAt W x := (radial_phase_smooth L A o x hr).continuousAt.rexp.mul test.1.continuous.continuousAt
      exact (((continuousAt_const.add h).mul (((continuousAt_const.sub h).add continuousAt_const).pow 2)).mul
        (w.pow 2)).div (continuousAt_const.mul (d.pow 4)) (by positivity)
    · intro x hx
      simp [S,W,image_eq_zero_of_nmem_tsupport hx]
  have num' : 3 ≤ N+1 := by omega
  have cap' : A*R ≤ ((N+1:ℕ):ℝ)/2 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have spec := punctured_flat_mass false num' amp rp cap' test
  have spectral : (∫ x, S x) ≤ ∫ x, (Real.exp (φ x)*tokamakLaplacian u x)^2 := by
    convert spec using 1 <;> apply integral_congr_ae <;> apply ae_of_all <;> intro x
    · by_cases hx : x∈tsupport u
      · have hr : 0<r x := (sc hx).1
        have eqh : h A (t x) = A*r x := by simp [h,t,Real.exp_log hr]
        have sl : slope false (N+1) A (t x) = L-A*r x+1 := by simp [T1PhysicalMode.slope,L,eqh]; ring
        change S x = (1+h A (t x))*(slope false (N+1) A (t x))^2*(Real.exp (phase false (N+1) A (t x))*u x)^2/(16*(r x)^4)
        rw [eqh,sl,model_phase_at N A hr]
      · simp [S,W,image_eq_zero_of_nmem_tsupport hx]
    · by_cases hx : x∈tsupport u
      · change (Real.exp (φ x)*tokamakLaplacian u x)^2 = (Real.exp (phase false (N+1) A (-Real.log (cartLength (x-o))))*tokamakLaplacian u x)^2
        rw [model_phase_at N A (sc hx).1]
      · simp [lap_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)]
  have pos (x : V) : 0 ≤ originalMass L A o u x := by
    have h0 := mul_nonneg amp (Real.sqrt_nonneg ((x-o)⬝ᵥ( x-o)))
    unfold originalMass
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith [show 0 ≤ A*r x from h0]) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) _)
  calc
    _ ≤ ∫ x, 16*S x := by
      apply integral_mono_of_nonneg (ae_of_all _ pos) (si.const_mul 16) (ae_of_all _ ?_)
      intro x
      by_cases hx : x∈tsupport u
      · obtain ⟨hr,hh,hs,_⟩ := sc hx
        change 1 ≤ L-A*r x at hs
        change 0 ≤ A*r x at hh
        have mul : 0 ≤ (1+A*r x)*(W x)^2/(r x)^4 := by positivity
        have step := mul_le_mul_of_nonneg_right (show (L-A*r x)^2 ≤ (L-A*r x+1)^2 by nlinarith) mul
        change (1+A*r x)*(L-A*r x)^2*(W x)^2/(r x)^4 ≤ 16*S x
        dsimp only [S]
        convert step using 1 <;> ring
      · simp [originalMass,S,W,image_eq_zero_of_nmem_tsupport hx]
    _ = 16*∫ x, S x := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left spectral (by norm_num)

private theorem raw_first_point {φ u : Scalar} {x : V} (hp : DifferentiableAt ℝ φ x)
    (hu : DifferentiableAt ℝ u x) (μ : ℝ) (hm : 0 ≤ μ) :
    let w := fun x => Real.exp (φ x)*u x
    μ*(Real.exp (φ x))^2*(grad u x⬝ᵥgrad u x) ≤
      2*(μ*(grad w x⬝ᵥgrad w x))+2*(μ*(grad φ x⬝ᵥgrad φ x)*(w x)^2) := by
  intro w
  have linear (i : Fin 3) : grad w x i = Real.exp (φ x)*grad u x i + w x * grad φ x i := by
    simp only [w,grad,fderiv_mul hp.exp hu,hp.hasFDerivAt.exp.fderiv,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have each (i : Fin 3) : (Real.exp (φ x))^2*(grad u x i*grad u x i) ≤
      2*(grad w x i*grad w x i)+2*((grad φ x i*grad φ x i)*(w x)^2) := by
    rw [linear i]
    nlinarith only [sq_nonneg (Real.exp (φ x)*grad u x i + 2*w x*grad φ x i)]
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  simpa only [dotProduct,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,mul_add,mul_assoc,
    mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left bound hm

/-- At an arbitrary centre and for every compact smooth punctured test, the
zeroth, raw gradient and all nine ordered raw Hessian entries have uniformly
bounded integrals. No independent mass estimate is among the hypotheses. -/
theorem unshifted_cartesian_layers {N : ℕ} (num : 3 ≤ N) {A R : ℝ} (amp : 0 ≤ A) (rp : 0<R)
    (cap : A*R ≤ (N:ℝ)/4) {u : Scalar} {o : V} (test : TokamakPuncturedTest o R u) :
    let L := (N:ℝ)+1/4
    let K := radialKappa L A o
    let φ := radialPhase L A o
    let rhs := ∫ x, (Real.exp (φ x)*tokamakLaplacian u x)^2
    (∫ x, originalMass L A o u x) ≤ 16*rhs ∧
    (∫ x, originalGradient L A o u x) ≤ 193*rhs ∧
    (∫ x, ∑ i, ∑ j, (K x*(Real.exp (φ x)*second i j u x))^2) ≤ 3375618*rhs := by
  intro L K φ rhs
  let w := fun x => Real.exp (φ x)*u x
  let G := gradEnergy A o w
  let Z := zeroEnergy L A o w
  let g := originalGradient L A o u
  have support : tsupport w = tsupport u := by
    apply congrArg closure
    ext x
    simp [Function.mem_support,w]
  have cw : HasCompactSupport w := by change IsCompact (tsupport w); rw [support]; exact test.2.1
  have sw : ContDiff ℝ ∞ w := weight_smooth_product test.1 (fun x hx => (radial_phase_smooth L A o x (test.2.2 hx).1).exp)
  have sec (x : V) (hx : x∈tsupport u) := physical_slope_sector num amp cap test hx
  have secw (x : V) (hx : x∈tsupport w) := sec x (support ▸ hx)
  have minus : (fun y => Real.exp (-φ y)*w y) = u := by
    funext y; dsimp [w]; rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have sf {x} (hx : x∈tsupport u) : ContDiffAt ℝ ∞ φ x := radial_phase_smooth L A o x (test.2.2 hx).1
  have zz (x : V) : Z x = originalMass L A o u x := by
    by_cases hx : x∈tsupport u
    · obtain ⟨hr,hh,_,le⟩ := sec x hx
      exact physical_mass_density u hr hh le
    · simp [Z,zeroEnergy,originalMass,w,image_eq_zero_of_nmem_tsupport hx]
  have gg {x : V} (hx : x∉tsupport u) : g x=0 ∧ G x=0 ∧ Z x=0 := by
    have uz := not_mem_tsupport_iff_eventuallyEq.mp hx
    have wz := not_mem_tsupport_iff_eventuallyEq.mp (show x∉tsupport w by rwa [support])
    simp [g,G,Z,originalGradient,gradEnergy,zeroEnergy,gradient_zero uz,gradient_zero wz,wz.self_of_nhds]
  have zi : Integrable Z := by
    apply integrable_test test.2.1 _ (fun _ hx => (gg hx).2.2)
    intro x hx
    have gφ := grad_smooth (sf hx)
    exact (((mu_smooth (k:=A) (sec x hx).1).mul ((dotCLM.contDiff.contDiffAt.comp x gφ).clm_apply gφ)).mul (sw.contDiffAt.pow 2)).continuousAt
  have gi : Integrable G := by
    apply integrable_test test.2.1 _ (fun _ hx => (gg hx).2.1)
    intro x hx
    have gw := grad_smooth (sw.contDiffAt (x:=x))
    exact ((mu_smooth (k:=A) (sec x hx).1).mul ((dotCLM.contDiff.contDiffAt.comp x gw).clm_apply gw)).continuousAt
  have rawi : Integrable g := by
    apply integrable_test test.2.1 _ (fun _ hx => (gg hx).1)
    intro x hx
    have gu := grad_smooth (test.1.contDiffAt (x:=x))
    exact (((mu_smooth (k:=A) (sec x hx).1).mul ((sf hx).exp.pow 2)).mul ((dotCLM.contDiff.contDiffAt.comp x gu).clm_apply gu)).continuousAt
  have cmp := integral_mono rawi ((gi.const_mul 2).add (zi.const_mul 2)) (fun x => show g x ≤ 2*G x+2*Z x by
    by_cases hx : x∈tsupport u
    · have h := (sec x hx).2.1
      exact raw_first_point ((sf hx).differentiableAt (by simp)) (test.1.differentiable (by simp) x) _
        (div_nonneg (by linarith) (sq_nonneg _))
    · obtain ⟨a,b,c⟩ := gg hx
      rw [a,b,c]; norm_num)
  change (∫ x, g x) ≤ ∫ x, 2*G x+2*Z x at cmp
  rw [integral_add (gi.const_mul 2) (zi.const_mul 2),integral_const_mul,integral_const_mul] at cmp
  have same (x : V) : flatConjugate φ w x = Real.exp (φ x)*tokamakLaplacian u x := by
    by_cases hx : x∈tsupport u
    · have e := actual_flat_conjugate (sf hx) (sw.contDiffAt (x:=x))
      rw [minus] at e
      exact e.symm
    · have uz := not_mem_tsupport_iff_eventuallyEq.mp hx
      have wz := not_mem_tsupport_iff_eventuallyEq.mp (show x∉tsupport w by rwa [support])
      simp [flatConjugate,div_gradient_laplacian sw.contDiffAt,lap_zero wz,lap_zero uz,gradient_zero wz,wz.self_of_nhds]
  have gradB : (∫ x, G x) ≤ 5*(∫ x, Z x)+(1/2)*rhs := by
    simp_rw [show rhs = ∫ x, (Real.exp (φ x)*tokamakLaplacian u x)^2 from rfl,← same]
    apply gradient_from_mass (φ:=φ) cw sw (fun x hx => ⟨mu_smooth (secw x hx).1,sf (support ▸ hx)⟩)
    intro x hx
    obtain ⟨r,h,s,c⟩ := secw x hx
    exact ⟨r,h,_,s,c,by rw [radial_phase_gradient L A o x r]; congr 1; ring⟩
  have hess := raw_hessian_from_mass cw sw secw
  change (∫ x, ∑ i, ∑ j, (K x*(Real.exp (φ x)*second i j (fun y => Real.exp (-φ y)*w y) x))^2) ≤
    17538*(∫ x, (Real.exp (φ x)*tokamakLaplacian (fun y => Real.exp (-φ y)*w y) x)^2)+209880*(∫ x, Z x) at hess
  rw [minus] at hess
  have m := unshifted_mass num amp rp cap test
  change (∫ x, originalMass L A o u x) ≤ 16*rhs at m
  have zm : (∫ x, Z x) ≤ 16*rhs := by simpa only [zz] using m
  exact ⟨m,by linarith only [cmp,gradB,zm], by dsimp only [rhs] at zm ⊢; linarith only [hess,zm]⟩

#print axioms unshifted_mass
#print axioms unshifted_cartesian_layers
end T1FlatModelLayers
