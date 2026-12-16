import QSR.TokamakAngularMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The angular mean of the divergence and of every component of the linear
strain contracted with an axisymmetric reference field. -/
noncomputable section
namespace QSR.TokamakTaylor
open QSR.CircleElimination Function Set MeasureTheory
open scoped Topology ContDiff Interval

private def MeanTerm (T : ℝ) (D : Set Plane) (g : Cyl → ℝ) : Prop :=
  ∀ w ∈ D, IntervalIntegrable (fun s => g (s,w)) volume 0 T ∧ (∫ s in (0:ℝ)..T, g (s,w)) = 0

private theorem MeanTerm.add {T D f g} (hf : MeanTerm T D f) (hg : MeanTerm T D g) :
    MeanTerm T D (fun q => f q + g q) := by
  intro w hw
  obtain ⟨fi,fz⟩ := hf w hw
  obtain ⟨gi,gz⟩ := hg w hw
  exact ⟨fi.add gi, by rw [intervalIntegral.integral_add fi gi, fz, gz, zero_add]⟩

private theorem MeanTerm.sub {T D f g} (hf : MeanTerm T D f) (hg : MeanTerm T D g) :
    MeanTerm T D (fun q => f q - g q) := by
  intro w hw
  obtain ⟨fi,fz⟩ := hf w hw
  obtain ⟨gi,gz⟩ := hg w hw
  exact ⟨fi.sub gi, by rw [intervalIntegral.integral_sub fi gi, fz, gz, sub_zero]⟩

private theorem MeanTerm.mulLeft {T D f} (hf : MeanTerm T D f) {k : Cyl → ℝ}
    (fixed : ∀ w ∈ D, ∀ s : ℝ, k (s,w) = k (0,w)) : MeanTerm T D (fun q => k q * f q) := by
  intro w hw
  obtain ⟨fi,fz⟩ := hf w hw
  simp only [fixed w hw]
  exact ⟨fi.const_mul _, by rw [intervalIntegral.integral_const_mul, fz, mul_zero]⟩

/-- Smooth physical displacements with vanishing angular mean and matching end
values give zero means for all four linear cylindrical observations. Reference
field components may vary with both transverse coordinates. -/
theorem cylindrical_linear_observations_angular_mean {D : Set Plane} (hd : IsOpen D) (T R : ℝ)
    (br bt bz r f z : Cyl → ℝ)
    (sr : ContDiffOn ℝ ∞ r (univ ×ˢ D)) (sf : ContDiffOn ℝ ∞ f (univ ×ˢ D))
    (sz : ContDiffOn ℝ ∞ z (univ ×ˢ D))
    (mr : AngularMeanZero T D r) (mf : AngularMeanZero T D f) (mz : AngularMeanZero T D z)
    (seam : ∀ w ∈ D, r (T,w) = r (0,w) ∧ f (T,w) = f (0,w) ∧ z (T,w) = z (0,w))
    (refFixed : ∀ w ∈ D, ∀ s : ℝ, br (s,w) = br (0,w) ∧ bt (s,w) = bt (0,w) ∧ bz (s,w) = bz (0,w)) :
    AngularMeanZero T D (cylindricalDiv R r f z) ∧
    AngularMeanZero T D (cylindricalStrainX R br bt bz r f z) ∧
    AngularMeanZero T D (cylindricalStrainT R br bt bz r f z) ∧
    AngularMeanZero T D (cylindricalStrainZ R br bt bz r f z) := by
  have op : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hd
  have term {g : Cyl → ℝ} (smooth : ContDiffOn ℝ ∞ g (univ ×ˢ D))
      (zero : AngularMeanZero T D g) : MeanTerm T D g := by
    intro w hw
    refine ⟨ContinuousOn.intervalIntegrable ?_,zero w hw⟩
    intro s _
    exact ((smooth.contDiffAt (op.mem_nhds ⟨mem_univ s,hw⟩)).continuousAt.comp
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have planar {g : Cyl → ℝ} (smooth : ContDiffOn ℝ ∞ g (univ ×ˢ D))
      (zero : AngularMeanZero T D g) (v : Plane) : MeanTerm T D (dir (0,v) g) :=
    term (smooth_iter op smooth (0,v) 1) (angularMeanZero_transverse hd smooth zero v)
  have angular {g : Cyl → ℝ} (smooth : ContDiffOn ℝ ∞ g (univ ×ˢ D))
      (period : ∀ w ∈ D, g (T,w) = g (0,w)) : MeanTerm T D (dir et g) :=
    term (smooth_iter op smooth et 1) (angularMeanZero_angular hd smooth period)
  have rx : MeanTerm T D (dir ex r) := planar sr mr (1,0)
  have ry : MeanTerm T D (dir ey r) := planar sr mr (0,1)
  have fx : MeanTerm T D (dir ex f) := planar sf mf (1,0)
  have fy : MeanTerm T D (dir ey f) := planar sf mf (0,1)
  have zx : MeanTerm T D (dir ex z) := planar sz mz (1,0)
  have zy : MeanTerm T D (dir ey z) := planar sz mz (0,1)
  have rt := angular sr (fun w hw => (seam w hw).1)
  have ft := angular sf (fun w hw => (seam w hw).2.1)
  have zt := angular sz (fun w hw => (seam w hw).2.2)
  have invR (w : Plane) (_ : w ∈ D) (s : ℝ) : inverseRadius R (s,w) = inverseRadius R (0,w) := rfl
  have hr w hw s := (refFixed w hw s).1
  have ht w hw s := (refFixed w hw s).2.1
  have hz w hw s := (refFixed w hw s).2.2
  have tt := ft.add (term sr mr)
  have xt := fx.add ((rt.sub (term sf mf)).mulLeft invR)
  have xz := ry.add zx
  have tz := fy.add (zt.mulLeft invR)
  have d : MeanTerm T D (cylindricalDiv R r f z) := (rx.add zy).add (tt.mulLeft invR)
  have x : MeanTerm T D (cylindricalStrainX R br bt bz r f z) :=
    (((rx.add rx).mulLeft hr).add (xt.mulLeft ht)).add (xz.mulLeft hz)
  have t : MeanTerm T D (cylindricalStrainT R br bt bz r f z) :=
    ((xt.mulLeft hr).add (((tt.add tt).mulLeft invR).mulLeft ht)).add (tz.mulLeft hz)
  have y : MeanTerm T D (cylindricalStrainZ R br bt bz r f z) :=
    ((xz.mulLeft hr).add (tz.mulLeft ht)).add ((zy.add zy).mulLeft hz)
  exact ⟨fun w hw => (d w hw).2, fun w hw => (x w hw).2,
    fun w hw => (t w hw).2, fun w hw => (y w hw).2⟩

/-- Subtracting the actual period average of a profile produces a zero-mean
displacement in any choice of angular origin, even one depending on the label. -/
theorem angularMeanZero_shift_sub_period_average {D : Set Plane} {T : ℝ} (hT : T ≠ 0)
    (g : Cyl → ℝ) (phase : Plane → ℝ)
    (continuous : ∀ w ∈ D, Continuous (fun s => g (s,w)))
    (periodic : ∀ w ∈ D, Periodic (fun s => g (s,w)) T) :
    AngularMeanZero T D (fun q => g (q.1 + phase q.2,q.2) -
      (∫ j in (0:ℝ)..T, g (j,q.2)) / T) := by
  intro w hw
  let h := fun s : ℝ => g (s,w)
  have shift : (∫ t in (0:ℝ)..T, h (t + phase w)) = ∫ t in (0:ℝ)..T, h t := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm T (phase w)] using (periodic w hw).intervalIntegral_add_eq (phase w) 0
  have intShift : IntervalIntegrable (fun s => h (s + phase w)) volume 0 T :=
    ((continuous w hw).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  change (∫ s in (0:ℝ)..T, h (s + phase w) - (∫ j in (0:ℝ)..T, h j)/T) = 0
  rw [intervalIntegral.integral_sub intShift intervalIntegrable_const,
    intervalIntegral.integral_const, shift, sub_zero, smul_eq_mul]
  field_simp

#print axioms cylindrical_linear_observations_angular_mean
#print axioms angularMeanZero_shift_sub_period_average
end QSR.TokamakTaylor
