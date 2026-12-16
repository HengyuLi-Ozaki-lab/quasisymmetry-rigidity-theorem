import QSR.Release2.base.t1_flat_model_estimate
import QSR.Release2.base.t2_transverse_energy

/-! The same physical phase for the Laplacian and first-order transport
on a fixed annulus around the centre of an inner tangent ball. -/
noncomputable section
namespace QSR.TokamakInterfaceWeight
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.RotationVariation
open T1ProductAssembly T1SecondOrderNorms MeasureTheory Filter Set Matrix
open scoped Topology ContDiff
open private coord_zero coord_cont from QSR.Release2.base.t1_second_order_norms
open private integrable_test lap_zero from QSR.Release2.base.t1_flat_model_layers
open private length_cont from QSR.TokamakRadialPhase

def interfacePhase (o : V) (R : ℝ) := radialPhase 1 (1/(8*R)) o
def annulus (o : V) (R : ℝ) := {x : V | R/4<cartLength (x-o) ∧ cartLength (x-o)<R}
def layerEnergy (o : V) (R τ : ℝ) (j : Fin 3) (u : Scalar) :=
  ∫ x, (Real.exp (τ*interfacePhase o R x))^2 * coordinateSquare j u x

private theorem phase_scale (τ R : ℝ) (o x : V) :
    radialPhase τ (τ/(8*R)) o x = τ*interfacePhase o R x := by
  unfold interfacePhase radialPhase
  ring

private theorem gain {τ h r s e : ℝ} {n : ℕ} (rp : 0<r) (cap : r≤1) (curv : τ ≤ 32*(1+h))
    (nh : 0≤1+h) :
    τ*s^2*e^2 ≤ 32*(s*(e*Real.sqrt (1+h))/r^n)^2 := by
  have d : (r^n)^2 ≤ 1 := pow_le_one₀ (pow_pos rp n).le (pow_le_one₀ rp.le cap)
  have p := (mul_le_mul_of_nonneg_right curv (mul_nonneg (sq_nonneg s) (sq_nonneg e))).trans
    (show 32*(1+h)*(s^2*e^2) ≤ 32*(s*(e*Real.sqrt (1+h)))^2 by
      rw [mul_pow,mul_pow,Real.sq_sqrt nh]; exact le_of_eq (by ring))
  have non : 0≤32*(s*(e*Real.sqrt (1+h)))^2 := by positivity
  have weak := mul_le_mul_of_nonneg_left d non
  rw [div_pow,←mul_div_assoc]
  apply le_trans _ ((le_div_iff₀ (sq_pos_of_pos (pow_pos rp n))).mpr (by simpa using weak))
  simpa only [mul_assoc] using p

private theorem curvature_gain {v u : ℝ} (h : v/32≤u) : v≤32*(1+u) := by linarith

/-- Each of the three squared Cartesian derivative layers, with gains
τ³, τ, and 1/τ. Neither the weight shape nor the annulus depends on N. -/
theorem annular_laplacian_energy {o : V} {R : ℝ} (rp : 0<R) (small : R≤1) {N : ℕ}
    (num : 3≤N) {u : Scalar} (su : ContDiff ℝ ∞ u) (cu : HasCompactSupport u)
    (supp : tsupport u ⊆ annulus o R) (j : Fin 3) :
    let τ := (N:ℝ)+1/4
    τ*(stage τ j)^2*layerEnergy o R τ j u ≤
      (32*5600^2)*(∫ x, (Real.exp (τ*interfacePhase o R x)*tokamakLaplacian u x)^2) := by
  intro τ
  let A := τ/(8*R)
  have nr : (3:ℝ)≤N := by exact_mod_cast num
  have hp : 0<τ := by dsimp [τ]; linarith
  have amp : 0≤A := div_nonneg hp.le (by positivity)
  have ar : A*R=τ/8 := by dsimp [A]; field_simp; ring
  have bound : A*R≤(N:ℝ)/4 := by rw [ar]; dsimp [τ]; linarith
  have test : TokamakPuncturedTest o R u := ⟨su,cu,fun x hx =>
    ⟨(by linarith [(supp hx).1] : 0<cartLength (x-o)),(supp hx).2⟩⟩
  let H := logProfile τ A
  let w := secondWeight o τ H j
  let q := fun x => (w x)^2*coordinateSquare j u x
  have iden (x : V) (hr : 0<cartLength (x-o)) :
      H (clock o x) = τ*interfacePhase o R x :=
    (log_profile_at_radius τ A o x hr).1.trans (phase_scale τ R o x)
  have smooth := log_profile_derivatives τ A
  have hcc : Continuous (deriv (deriv H)) := by
    dsimp only [H]; rw [smooth.2.2]; exact continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have rad := length_cont o
  have qi : Integrable q := by
    apply integrable_test cu
    · intro x hx
      have hr := (test.2.2 hx).1
      have t : ContinuousAt (clock o) x := (rad.continuousAt.log hr.ne').neg
      have wt : ContinuousAt w x :=
        (continuousAt_const.mul ((smooth.1.continuous.continuousAt.comp t).rexp.mul
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (hcc.continuousAt.comp t))))).div
          (rad.continuousAt.pow _) (pow_ne_zero _ hr.ne')
      exact (wt.pow 2).mul (coord_cont su j).continuousAt
    · intro x hx
      simp [q,coord_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)]
  let left := fun x => τ*(stage τ j)^2*((Real.exp (τ*interfacePhase o R x))^2*coordinateSquare j u x)
  have pos (x : V) : 0≤coordinateSquare j u x := by
    have h := frechet_square_le_coordinates su x j
    linarith only [h,sq_nonneg ‖iteratedFDeriv ℝ j.val u x‖]
  have compare (x : V) : left x ≤ 32*q x := by
    by_cases hx : x∈tsupport u
    · let r := cartLength (x-o)
      have hr := (test.2.2 hx).1
      have ceil : r≤1 := (supp hx).2.le.trans small
      have curv : τ≤32*(1+A*r) := by
        have lb := mul_le_mul_of_nonneg_left (supp hx).1.le amp
        change A*(R/4) ≤ A*r at lb
        rw [show A*(R/4) = τ/32 by linarith only [ar]] at lb
        exact curvature_gain lb
      have eqw : w x=stage τ j*(Real.exp (τ*interfacePhase o R x)*Real.sqrt (1+A*r))/r^(2-j.val) := by
        dsimp only [w,secondWeight]
        rw [iden x hr]
        exact congrArg (fun v : ℝ => stage τ j*(Real.exp (τ*interfacePhase o R x)*Real.sqrt (1+v))/r^(2-j.val))
          (log_profile_at_radius τ A o x hr).2
      have base := gain (s:=stage τ j) (e:=Real.exp (τ*interfacePhase o R x)) (n:=2-j.val) hr ceil curv
        (show 0≤1+A*r by positivity)
      rw [← eqw] at base
      simpa only [left,q,mul_assoc] using mul_le_mul_of_nonneg_right base (pos x)
    · simp [left,q,coord_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)]
  have nn (x : V) : 0≤left x := mul_nonneg (mul_nonneg hp.le (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (pos x))
  have result := integral_mono_of_nonneg (ae_of_all _ nn) (qi.const_mul 32) (ae_of_all _ compare)
  change (∫ x, τ*(stage τ j)^2*((Real.exp (τ*interfacePhase o R x))^2*coordinateSquare j u x)) ≤ ∫ x,32*q x at result
  rw [integral_const_mul,integral_const_mul] at result
  have model := T1FlatModelEstimate.unshifted_coordinate_energy num amp rp bound
    (τ:=τ) (by dsimp [τ]; linarith) (by dsimp [τ]; linarith) test j
  change (∫ x,q x) ≤ 5600^2*(∫ x, (Real.exp (H (clock o x))*tokamakLaplacian u x)^2) at model
  have same : (∫ x, (Real.exp (H (clock o x))*tokamakLaplacian u x)^2) =
      ∫ x, (Real.exp (τ*interfacePhase o R x)*tokamakLaplacian u x)^2 := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x∈tsupport u
    · rw [iden x (test.2.2 hx).1]
    · simp [lap_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)]
  rw [same] at model
  exact result.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left model (by norm_num : (0:ℝ)≤32))

/-- Both estimates hold on the same open patch with the same exponential,
the same unbounded sequence and constants chosen before either test. -/
theorem common_weight_patch {Z : Field} {o z : V} {R : ℝ} (rp : 0<R) (small : R≤1)
    (inside : z∈annulus o R) (sz : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ Z x)
    (trans : act Z (interfacePhase o R) z≠0) :
    ∃ (U : Set V) (k t : ℝ), IsOpen U ∧ z∈U ∧ U⊆annulus o R ∧ 0<k ∧ 0<t ∧
      ∀ (N : ℕ), 3≤N → let τ := (N:ℝ)+1/4
        t≤τ → ∀ (f : Scalar), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f⊆U →
          (∀ j : Fin 3, τ*(stage τ j)^2*layerEnergy o R τ j f ≤
            (32*5600^2)*(∫ x, (Real.exp (τ*interfacePhase o R x)*tokamakLaplacian f x)^2)) ∧
          (τ*k)^2*(∫ x, (Real.exp (τ*interfacePhase o R x)*f x)^2) ≤
            ∫ x, (Real.exp (τ*interfacePhase o R x)*act Z f x)^2 := by
  have op : IsOpen (annulus o R) :=
    (isOpen_lt continuous_const (length_cont o)).inter (isOpen_lt (length_cont o) continuous_const)
  have ph (x : V) (hx : x∈annulus o R) : ContDiffAt ℝ ∞ (interfacePhase o R) x :=
    radial_phase_smooth _ _ _ _ (lt_trans (by linarith : 0<R/4) hx.1)
  have data : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ Z x ∧ ContDiffAt ℝ ∞ (interfacePhase o R) x ∧
      ContinuousAt (fun _ : V => (0:ℝ)) x := by
    filter_upwards [sz,op.mem_nhds inside] with x zx hx
    exact ⟨zx,ph x hx,continuousAt_const⟩
  obtain ⟨W,k,t,ow,zw,kp,tp,est⟩ := QSR.TokamakTransverseEnergy.transverse_transport_patch_ne data trans
  refine ⟨W∩annulus o R,k,t,ow.inter op,⟨zw,inside⟩,inter_subset_right,kp,tp,?_⟩
  intro N num τ large f sf cf sub
  have sa := sub.trans inter_subset_right
  refine ⟨fun j => annular_laplacian_energy rp small num sf cf sa j,?_⟩
  have coercive (w : Scalar) (wc : HasCompactSupport w) (ws : ContDiff ℝ ∞ w)
      (supp : tsupport w⊆W∩annulus o R) := est τ large w wc ws (supp.trans inter_subset_left)
  have h := QSR.TokamakTransverseEnergy.physical_weighted_transport
    (fun x (hx : x∈W∩annulus o R) => ph x hx.2) coercive cf sf sub
  simpa only [zero_mul,add_zero] using h

#print axioms annular_laplacian_energy
#print axioms common_weight_patch
end QSR.TokamakInterfaceWeight
