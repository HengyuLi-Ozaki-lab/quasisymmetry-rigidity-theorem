import QSR.Release2.front_residuals.transport_density

/-! Put the chart result into the second line of the actual physical box's SliceSources. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontGreen QSR.CircleEnergy
open QSR.ProjectedTransport Set MeasureTheory
open scoped ContDiff Interval Topology

private theorem shift (s₀ h : ℝ) (b : ℝ→ℝ) :
    (∫ s in (s₀-h)..(s₀+h), b s)=∫ w in -h..h,b (s₀+w) := by
  rw [intervalIntegral.integral_comp_add_left (f:=b),sub_eq_add_neg]

theorem physical_second_row (D : PhysicalBox) {h : ℝ} (hp : 0<h) (per : D.period=1)
    (r₀ : D.r₀= -h) (r₁ : D.r₁=h) (P : Smooth) (g : Fin 3→Smooth) (v e : Smooth)
    (U : Fin 3→Loop 1) (vel : Loop 1) (s₀ l τ K M : ℝ) (kn : 0≤K)
    {φ χ : ℝ→ℝ} (cf : Continuous φ) (cχ : ContDiff ℝ ∞ χ)
    (phase : ∀ w∈Icc (-h) h,∀ t∈Icc (0:ℝ) 1, P (boxPoint D l w t)=φ (s₀+w))
    (velocity : ∀ w∈Icc (-h) h,∀ t∈Icc (0:ℝ) 1,v (boxPoint D l w t)=χ (s₀+w)*vel (s₀+w,t))
    (point : ∀ w∈Icc (-h) h,∀ t∈Icc (0:ℝ) 1,sourceSquares U vel.val χ (s₀+w,t)≤M*physicalMass g v e (boxPoint D l w t))
    (transport : τ^2*(∫ s in (s₀-h)..(s₀+h),weight τ φ s*(χ s^2*energy 1 vel.val s))≤
        K*∫ s in (s₀-h)..(s₀+h),weight τ φ s*(χ s^2*(energy 1 vel.val s+secondEnergy 1 (fun i => (U i).val) s)+deriv χ s^2*energy 1 vel.val s)) :
    D.slice (cn (τ^2)*density τ P (square v)) l ≤
      (K*M)*D.slice (lowerDensity τ P g v+layerDensity τ P g hessSq+density τ P (square e)) l := by
  let Y := fun z : ℝ×ℝ => boxPoint D l z.1 z.2
  let G := lowerDensity τ P g v+layerDensity τ P g hessSq+density τ P (square e)
  have cY : Continuous Y := param_cont D l
  have cG : Continuous (fun z : ℝ×ℝ => G (Y z)) := G.regular.continuous.comp cY
  have circleG : Continuous (fun w => ∫ t in (0:ℝ)..1,G (Y (w,t))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cG 0 1
  let Z := fun s => χ s^2*(energy 1 vel.val s+secondEnergy 1 (fun i => (U i).val) s)+deriv χ s^2*energy 1 vel.val s
  have ev := energy_cont vel.smooth.continuous
  have cz : Continuous Z := ((cχ.continuous.pow 2).mul (ev.add (second_cont U))).add
    (((contDiff_infty_iff_deriv.mp cχ).2.continuous.pow 2).mul ev)
  have cw : Continuous (weight τ φ) := (continuous_const.mul cf).rexp
  have lr : -h≤h := by linarith
  have LHS : D.slice (cn (τ^2)*density τ P (square v)) l=
      τ^2*(∫ s in (s₀-h)..(s₀+h),weight τ φ s*(χ s^2*energy 1 vel.val s)) := by
    rw [actual_slice D hp.le per r₀ r₁,shift,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro w hw
    rw [uIcc_of_le lr] at hw
    change (∫ t in (0:ℝ)..1,(cn (τ^2)*density τ P (square v)) (boxPoint D l w t))=_
    dsimp only
    rw [show τ^2*(weight τ φ (s₀+w)*(χ (s₀+w)^2*energy 1 vel.val (s₀+w)))=
      (τ^2*weight τ φ (s₀+w)*χ (s₀+w)^2)*energy 1 vel.val (s₀+w) by ring,energy,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [mul_val,cn_val,density_value,square,phase w hw t ht,velocity w hw t ht,weight]
    ring
  have RHS : (∫ s in (s₀-h)..(s₀+h),weight τ φ s*Z s)≤M*D.slice G l := by
    rw [actual_slice D hp.le per r₀ r₁,shift,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ:=volume) lr
      (((cw.mul cz).comp (continuous_const.add continuous_id)).intervalIntegrable ..)
      ((continuous_const.mul circleG).intervalIntegrable ..)
    intro w hw
    have z : Z (s₀+w)=∫ t in (0:ℝ)..1,sourceSquares U vel.val χ (s₀+w,t) := (circle_sourceSquares U vel χ _).symm
    change weight τ φ (s₀+w)*Z (s₀+w)≤M*∫ t in (0:ℝ)..1,G (Y (w,t))
    rw [z,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
    have sv : Continuous (fun t : ℝ => vel (s₀+w,t)^2) :=
      (vel.smooth.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
    have sj : Continuous (fun t : ℝ => jetSquares U (s₀+w,t)) :=
      (jetSquares_cont U).comp (continuous_const.prodMk continuous_id)
    have cs : Continuous (fun t : ℝ => sourceSquares U vel.val χ (s₀+w,t)) :=
      ((continuous_const (y:=χ (s₀+w)^2)).mul (sv.add sj)).add ((continuous_const (y:=deriv χ (s₀+w)^2)).mul sv)
    have gc : Continuous (fun t : ℝ => G (Y (w,t))) := cG.comp (continuous_const.prodMk continuous_id)
    apply intervalIntegral.integral_mono_on zero_le_one ((continuous_const.mul cs).intervalIntegrable ..)
      ((continuous_const.mul gc).intervalIntegrable ..)
    intro t ht
    have pv := point w hw t ht
    change _≤M*(lowerDensity τ P g v+layerDensity τ P g hessSq+density τ P (square e)) (boxPoint D l w t)
    rw [source_density,phase w hw t ht,mul_left_comm]
    exact mul_le_mul_of_nonneg_left pv (Real.exp_pos _).le
  rw [LHS]
  exact transport.trans ((mul_le_mul_of_nonneg_left RHS kn).trans_eq (mul_assoc ..).symm)

#print axioms physical_second_row
end QSR.FrontResidual
