import QSR.Release2.base.t1_flat_model_layers
import QSR.Release2.base.t1_second_order_norms

/-! The unshifted flat-model estimate with the exact three `eLpNorm` layers
of the fourth-order composition, for every integer independent of the test. -/
noncomputable section
namespace T1FlatModelEstimate
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy QSR.TokamakScalarCommutator
open T1ProductAssembly T1SecondOrderNorms T1FlatModelLayers T1RadialHessian MeasureTheory Filter Set Matrix Finset
open scoped Topology ContDiff ENNReal
open private coord_zero coord_cont from QSR.Release2.base.t1_second_order_norms
open private physical_slope_sector lap_zero from QSR.Release2.base.t1_flat_model_layers
open private radius_smooth from QSR.Release2.base.t1_radial_hessian

/-- The physical densities controlled in the raw model result. -/
private def density (j : Fin 3) (L A : ℝ) (o : V) (u : Scalar) (x : V) : ℝ :=
  ![originalMass L A o u x, originalGradient L A o u x,
    ∑ i, ∑ k, (radialKappa L A o x*(Real.exp (radialPhase L A o x)*second i k u x))^2] j

private theorem unpack (N : ℕ) {A : ℝ} {o x : V} {u : Scalar} {τ : ℝ} (j : Fin 3)
    (hr : 0<cartLength (x-o)) (hh : 0≤A*cartLength (x-o))
    (hs : 1≤(N:ℝ)+1/4-A*cartLength (x-o)) (ht : 0<τ)
    (fwd : τ≤3*((N:ℝ)+1/4-A*cartLength (x-o))) (rev : (N:ℝ)+1/4-A*cartLength (x-o)≤3*τ) :
    let L := (N:ℝ)+1/4
    (secondWeight o τ (logProfile L A) j x)^2*coordinateSquare j u x ≤ 9*density j L A o u x := by
  intro L
  let r := cartLength (x-o)
  let s := L-A*r
  let a := 1+A*r
  let e := Real.exp (radialPhase L A o x)
  have ss : 0<s := zero_lt_one.trans_le hs
  have aa : 0≤a := by dsimp [a,r]; linarith
  obtain ⟨phase,curv⟩ := log_profile_at_radius L A o x hr
  have weight (k : Fin 3) : secondWeight o τ (logProfile L A) k x = stage τ k*(e*Real.sqrt a)/r^(2-k.val) := by
    unfold secondWeight clock radius; rw [phase,curv]
  fin_cases j
  · rw [weight]
    change (τ*(e*Real.sqrt a)/r^2)^2*(u x)^2 ≤ 9*(a*s^2*(e*u x)^2/r^4)
    have le := pow_le_pow_left₀ ht.le fwd 2
    change τ^2 ≤ (3*s)^2 at le
    have nz : 0 ≤ (a*e^2*(u x)^2/r^4) := by positivity
    have h := mul_le_mul_of_nonneg_right le nz
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt aa]
    convert h using 1 <;> ring
  · rw [weight]
    change (1*(e*Real.sqrt a)/r^1)^2*(grad u x ⬝ᵥ grad u x) ≤ 9*((a/r^2)*e^2*(grad u x ⬝ᵥ grad u x))
    simp only [one_mul,pow_one,div_pow,mul_pow,Real.sq_sqrt aa]
    have nz : 0 ≤ (a/r^2)*e^2*(grad u x ⬝ᵥ grad u x) := by
      exact mul_nonneg (mul_nonneg (div_nonneg aa (sq_nonneg _)) (sq_nonneg _))
        (sum_nonneg fun i _ => mul_self_nonneg _)
    linarith only [show (e^2*a/r^2)*(grad u x⬝ᵥgrad u x) = (a/r^2)*e^2*(grad u x⬝ᵥgrad u x) by ring,nz]
  · rw [weight]
    change (τ⁻¹*(e*Real.sqrt a)/r^0)^2*(∑ i,∑ k,(second i k u x)^2) ≤
      9*(∑ i,∑ k, ((Real.sqrt a/s)*(e*second i k u x))^2)
    simp only [pow_zero,div_one,mul_pow,Real.sq_sqrt aa,div_pow,← mul_assoc,← mul_sum]
    have le := pow_le_pow_left₀ ss.le rev 2
    change s^2 ≤ (3*τ)^2 at le
    have inv : (τ⁻¹)^2 ≤ 9/s^2 := by
      rw [inv_pow,← one_div]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith only [le]
    have nn : 0≤e^2*a*(∑ i,∑ k,(second i k u x)^2) := mul_nonneg (mul_nonneg (sq_nonneg _) aa)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    convert mul_le_mul_of_nonneg_right inv nn using 1 <;> ring

private theorem density_integrable {N : ℕ} (num : 3≤N) {A R : ℝ} (amp : 0≤A) (cap : A*R ≤ (N:ℝ)/4)
    {o : V} {u : Scalar} (test : TokamakPuncturedTest o R u) (j : Fin 3) :
    Integrable (density j ((N:ℝ)+1/4) A o u) := by
  let L := (N:ℝ)+1/4
  let f := density j L A o u
  have df := @compact_weighted_test f u test.2.1
  have c := df (fun x hx => show ContinuousAt f x by
    obtain ⟨hr,hh,hs,_⟩ := physical_slope_sector num amp cap test hx
    have phase := (radial_phase_smooth L A o x hr).exp.continuousAt
    have r := (radius_smooth o x hr).continuousAt
    have h : ContinuousAt (fun y => A*cartLength (y-o)) x := continuousAt_const.mul r
    have k := (radial_kappa_smooth (L:=L) hr (by linarith : 0<1+A*cartLength (x-o)) (by dsimp only [L]; linarith : 0<L-A*cartLength (x-o))).continuousAt
    fin_cases j
    · exact ((((continuousAt_const.add h).mul ((continuousAt_const.sub h).pow 2)).mul ((phase.mul test.1.continuous.continuousAt).pow 2)).div (r.pow 4) (pow_ne_zero _ hr.ne'))
    · exact ((((continuousAt_const.add h).div (r.pow 2) (pow_ne_zero _ hr.ne')).mul (phase.pow 2)).mul ((coord_cont test.1 1).continuousAt))
    · have sm (i k : Fin 3) : ContinuousAt (second i k u) x := by
        exact ((((test.1.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=basisVec k))).fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=basisVec i))).continuous.continuousAt
      change ContinuousAt (fun y => ∑ i,∑ k,(radialKappa L A o y*(Real.exp (radialPhase L A o y)*second i k u y))^2) x
      have sum3 {f : Fin 3 → Scalar} (c : ∀ i,ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i, f i y) x := by
        simp only [Fin.sum_univ_three]; exact ((c 0).add (c 1)).add (c 2)
      exact sum3 (fun i => sum3 (fun j => (k.mul (phase.mul (sm i j))).pow 2))) (fun x hx => by
        have z := not_mem_tsupport_iff_eventuallyEq.mp hx
        have g := coord_zero z 1
        have d := coord_zero z 2
        change grad u x⬝ᵥgrad u x = 0 at g
        change (∑ i,∑ k,(second i k u x)^2)=0 at d
        fin_cases j <;> simp [f,density,originalMass,originalGradient,z.self_of_nhds,g,mul_pow,←mul_assoc,←mul_sum,d])
  exact c.1.integrable_of_hasCompactSupport c.2

/-- Coordinate energies for one fixed test, available also to the low-sector
perturbation before passing to its local operator. -/
theorem unshifted_coordinate_energy {N : ℕ} (num : 3≤N) {A R τ : ℝ} (amp : 0≤A) (rp : 0<R)
    (cap : A*R ≤ (N:ℝ)/4) (τlow : (N:ℝ)/2 ≤ τ) (τhigh : τ ≤ 2*(N:ℝ)) {o : V} {u : Scalar}
    (test : TokamakPuncturedTest o R u) (j : Fin 3) :
    let H := logProfile ((N:ℝ)+1/4) A
    (∫ x, (secondWeight o τ H j x)^2*coordinateSquare j u x) ≤
      5600^2*(∫ x,(Real.exp (H (clock o x))*tokamakLaplacian u x)^2) := by
  let L := (N:ℝ)+1/4
  dsimp only
  let rhs := ∫ x, (Real.exp (radialPhase L A o x)*tokamakLaplacian u x)^2
  have same : (∫ x, (Real.exp (logProfile L A (clock o x))*tokamakLaplacian u x)^2) = rhs := by
    apply integral_congr_ae; apply ae_of_all; intro x
    by_cases hx : x∈tsupport u
    · change (Real.exp (logProfile L A (-Real.log (cartLength (x-o))))*tokamakLaplacian u x)^2 = _
      rw [(log_profile_at_radius L A o x (test.2.2 hx).1).1]
    · simp [lap_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)]
  rw [same]
  have numR : (3:ℝ) ≤ N := by exact_mod_cast num
  have large : 0 < τ := by linarith
  let q := fun x => (secondWeight o τ (logProfile L A) j x)^2*coordinateSquare j u x
  let raw := density j L A o u
  have pos (x : V) : 0≤q x := by
    have h := frechet_square_le_coordinates test.1 x j
    exact mul_nonneg (sq_nonneg _) (by linarith only [h,sq_nonneg ‖iteratedFDeriv ℝ j.val u x‖])
  have compare (x : V) : q x ≤ 9*raw x := by
    by_cases hx : x∈tsupport u
    · obtain ⟨hr,hh,hs,_⟩ := physical_slope_sector num amp cap test hx
      have hcap := (mul_le_mul_of_nonneg_left (test.2.2 hx).2.le amp).trans cap
      exact unpack N j hr hh hs large (by linarith) (by linarith)
    · have z := not_mem_tsupport_iff_eventuallyEq.mp hx
      have g := coord_zero z 1
      have d := coord_zero z 2
      change grad u x⬝ᵥgrad u x=0 at g
      change (∑ i,∑ k,(second i k u x)^2)=0 at d
      dsimp only [q,raw]; rw [coord_zero z, mul_zero]
      fin_cases j <;> simp [density,originalMass,originalGradient,z.self_of_nhds,g,mul_pow,←mul_assoc,←mul_sum,d]
  have ri := density_integrable num amp cap test j
  have h := integral_mono_of_nonneg (ae_of_all _ pos) (ri.const_mul 9) (ae_of_all _ compare)
  change (∫ x,q x) ≤ ∫ x,9*raw x at h
  rw [integral_const_mul] at h
  obtain ⟨m,g,d⟩ := unshifted_cartesian_layers num amp rp cap test
  have non : 0≤rhs := integral_nonneg fun _ => sq_nonneg _
  have rawBound : (∫ x,raw x) ≤ 3375618*rhs := by
    fin_cases j
    · change (∫ x, originalMass L A o u x) ≤ _
      change (∫ x, originalMass L A o u x) ≤ 16*rhs at m
      linarith only [m,non]
    · change (∫ x, originalGradient L A o u x) ≤ _
      change (∫ x, originalGradient L A o u x) ≤ 193*rhs at g
      linarith only [g,non]
    · exact d
  change (∫ x,q x) ≤ 5600^2*rhs
  linarith only [h,rawBound,non]

/-- The numerical Carleman scale `τ` may vary by a factor two around `N`.
The same constant works on all punctured centres, radii and amplitudes. -/
theorem unshifted_flat_estimate {N : ℕ} (num : 3≤N) {A R τ : ℝ} (amp : 0≤A) (rp : 0<R)
    (cap : A*R ≤ (N:ℝ)/4) (τlow : (N:ℝ)/2 ≤ τ) (τhigh : τ ≤ 2*(N:ℝ)) (o : V) :
    SecondOrderEstimate tokamakLaplacian o R τ 16800 (logProfile ((N:ℝ)+1/4) A) := by
  let L := (N:ℝ)+1/4
  obtain ⟨sh,_,dc⟩ := log_profile_derivatives L A
  have hcc : Continuous (deriv (deriv (logProfile L A))) := by rw [dc]; exact continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have near (u : Scalar) (test : TokamakPuncturedTest o R u) (x : V) (_hx : x∈tsupport u) := (punctured_test_laplacian test).1.continuous.continuousAt (x:=x)
  have off (u : Scalar) (_test : TokamakPuncturedTest o R u) (x : V) (hx : x∉tsupport u) := lap_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)
  have bound := secondOrderEstimate_of_coordinate_energy (C:=5600) (τ:=τ) (by norm_num) sh.continuous hcc near off
    (fun _ test j => unshifted_coordinate_energy num amp rp cap τlow τhigh test j)
  norm_num at bound
  exact bound

#print axioms unshifted_coordinate_energy
#print axioms unshifted_flat_estimate
end T1FlatModelEstimate
