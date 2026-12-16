import QSR.TokamakClock
import QSR.TokamakStrainRows

/-! Subtracting the angular average and extracting actual homogeneous Taylor
coefficients in the transverse plane on a whole physical product tube. -/
noncomputable section
namespace QSR.TokamakTaylor
open QSR.CircleElimination QSR.Target Function Filter Set MeasureTheory
open scoped Topology ContDiff Interval

/-- Zero unnormalized angular integral at each physical transverse point. -/
def AngularMeanZero (T : ℝ) (D : Set Plane) (f : Cyl → ℝ) : Prop :=
  ∀ w ∈ D, (∫ s in (0:ℝ)..T, f (s,w)) = 0

section
variable {D : Set Plane} (hd : IsOpen D) {T : ℝ} {f : Cyl → ℝ}
include hd

private theorem angle_integrable (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D)) {w : Plane} (hw : w ∈ D) :
    IntervalIntegrable (fun t : ℝ => f (t,w)) volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  intro t _
  exact ((hf.contDiffAt ((isOpen_univ.prod hd).mem_nhds ⟨mem_univ t,hw⟩)).continuousAt.comp
    (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

/-- A true transverse derivative of a zero-mean displacement still has zero
angular mean. Smoothness is restricted to the product with the open disk. -/
theorem angularMeanZero_transverse (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D))
    (zero : AngularMeanZero T D f) (v : Plane) : AngularMeanZero T D (dir (0,v) f) := by
  intro w hw
  let F : Plane × ℝ → ℝ := fun q => f q.swap
  have smooth (x : Plane) (hx : x ∈ D) (s : ℝ) (_ : s ∈ uIcc 0 T) : ContDiffAt ℝ ∞ F (x,s) :=
    (hf.contDiffAt ((isOpen_univ.prod hd).mem_nhds (show (s,x) ∈ univ ×ˢ D from ⟨trivial,hx⟩))).comp
      (x,s) (contDiffAt_snd.prodMk contDiffAt_fst)
  let L := fun s : ℝ => (fderiv ℝ F (w,s)).comp (ContinuousLinearMap.inl ℝ Plane ℝ)
  have reg : IntervalIntegrable L volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    have h := ((smooth w hw s hs).fderiv_right (m := ∞) (by simp)).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inl ℝ Plane ℝ))
    exact (h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have d := clock_integral_partial hd smooth hw
  have eqn : (fun x : Plane => ∫ s in (0:ℝ)..T, F (x,s)) =ᶠ[𝓝 w] fun _ => (0:ℝ) :=
    Filter.mem_of_superset (hd.mem_nhds hw) fun x hx => zero x hx
  have kill := congrArg (fun l : Plane →L[ℝ] ℝ => l v) (d.fderiv.symm.trans eqn.fderiv_eq)
  change (∫ s in (0:ℝ)..T, L s) v = _ at kill
  rw [ContinuousLinearMap.intervalIntegral_apply reg] at kill
  refine (intervalIntegral.integral_congr (fun s _ => ?_)).trans (by simpa using kill)
  have sf := hf.contDiffAt ((isOpen_univ.prod hd).mem_nhds (show (s,w) ∈ univ ×ˢ D from ⟨trivial,hw⟩))
  have sw : HasFDerivAt (Prod.swap : Plane × ℝ → Cyl)
      ((ContinuousLinearMap.snd ℝ Plane ℝ).prod (ContinuousLinearMap.fst ℝ Plane ℝ)) (w,s) :=
    (hasFDerivAt_snd).prodMk hasFDerivAt_fst
  change fderiv ℝ f (s,w) (0,v) = fderiv ℝ (f ∘ Prod.swap) (w,s) (v,0)
  rw [((sf.differentiableAt (by simp)).hasFDerivAt.comp (w,s) sw).fderiv]
  rfl

/-- The angular derivative integrates to zero when the two end values agree. -/
theorem angularMeanZero_angular (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D))
    (seam : ∀ w ∈ D, f (T,w) = f (0,w)) : AngularMeanZero T D (dir et f) := by
  intro w hw
  have der (s : ℝ) (_ : s ∈ uIcc 0 T) : HasDerivAt (fun t : ℝ => f (t,w)) (dir et f (s,w)) s :=
    ((hf.contDiffAt ((isOpen_univ.prod hd).mem_nhds ⟨mem_univ s,hw⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der
    (angle_integrable hd (smooth_iter (isOpen_univ.prod hd) hf et 1) hw),seam w hw,sub_self]

private theorem zero_iter (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D))
    (zero : AngularMeanZero T D f) (v : Plane) (n : ℕ) :
    AngularMeanZero T D ((dir (0,v))^[n] f) := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    rw [iterate_succ_apply']
    exact angularMeanZero_transverse hd (smooth_iter (isOpen_univ.prod hd) hf _ n) ih v

/-- At every order, angle independence of a Taylor layer and zero physical
angular average force that full layer to vanish. -/
theorem zero_layer_of_angular_mean {j : ℕ} (hT : T ≠ 0) (center : (0 : Plane) ∈ D)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D)) (zero : AngularMeanZero T D f)
    (inv : ∀ s p, transverseTerm j f s p = transverseTerm j f 0 p) :
    transverseTerm j f = 0 := by
  funext s p
  rw [inv s p]
  have op : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hd
  have smooth (i : ℕ) := smooth_iter op (smooth_iter op hf ey (j-i)) ex i
  have part (i : ℕ) : (∫ t in (0:ℝ)..T, ((dir ex)^[i] ((dir ey)^[j-i] f)) (t,(0,0))) = 0 :=
    zero_iter hd (smooth_iter op hf ey (j-i)) (zero_iter hd hf zero (0,1) (j-i)) (1,0) i 0 center
  have eqn := intervalIntegral.integral_congr (μ := volume) (a := (0:ℝ)) (b := T) fun t _ => inv t p
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at eqn
  have van : (∫ t in (0:ℝ)..T, transverseTerm j f t p) = 0 := by
    unfold transverseTerm
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_eq_zero
      intro i _
      simp only [coefficient, div_eq_mul_inv, intervalIntegral.integral_mul_const, part i, zero_mul]
    · intro i _
      exact ((((angle_integrable hd (smooth i) center).div_const _).div_const _).mul_const _).mul_const _
  exact (mul_eq_zero.mp (eqn.symm.trans van)).resolve_left hT

/-- Componentwise invariance under rotation, in the physical moving frame,
on the entire lifted product chart. -/
def AngleIndependent (D : Set Plane) (f : Cyl → ℝ) : Prop :=
  ∀ θ w, w ∈ D → f (θ,w) = f (0,w)

private theorem invariant_normal {f : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D))
    (inv : AngleIndependent D f) (v : Plane) : AngleIndependent D (dir (0,v) f) := by
  intro θ w hw
  have e : (fun y : Plane => f (θ,y)) =ᶠ[𝓝 w] fun y => f (0,y) :=
    Filter.mem_of_superset (hd.mem_nhds hw) fun y hy => inv θ y hy
  have dd (s : ℝ) : fderiv ℝ (fun y : Plane => f (s,y)) w v = dir (0,v) f (s,w) := by
    have sq := (hf.contDiffAt ((isOpen_univ.prod hd).mem_nhds
      (show (s,w) ∈ univ ×ˢ D from ⟨trivial,hw⟩))).differentiableAt (by simp)
    exact DFunLike.congr_fun (sq.hasFDerivAt.comp w (hasFDerivAt_prodMk_right s w)).fderiv v
  exact (dd θ).symm.trans ((DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) v).trans (dd 0))

private theorem invariant_iter {f : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D))
    (inv : AngleIndependent D f) (v : Plane) (n : ℕ) :
    AngleIndependent D ((dir (0,v))^[n] f) := by
  induction n with
  | zero => exact inv
  | succ n ih =>
    rw [iterate_succ_apply']
    exact invariant_normal hd (smooth_iter (isOpen_univ.prod hd) hf _ n) ih v

/-- A rotation-invariant full pullback with a zero-mean linear part has zero
linear Taylor term at every degree below the nonlinear remainder. -/
theorem zero_layer_of_invariant_sum {g : Cyl → ℝ} {j : ℕ} (hT : T ≠ 0) (center : (0 : Plane) ∈ D)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D)) (hg : ContDiffOn ℝ ∞ g (univ ×ˢ D))
    (zero : AngularMeanZero T D f) (inv : AngleIndependent D (fun q => f q + g q))
    (flat : transverseTerm j g = 0) : transverseTerm j f = 0 := by
  let l := fun q => f q + g q
  have hl := hf.add hg
  have op : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hd
  have eqn (θ : ℝ) (p : Plane) : transverseTerm j l θ p = transverseTerm j l 0 p := by
    unfold transverseTerm
    apply Finset.sum_congr rfl
    intro i _
    have h := invariant_iter hd (smooth_iter op hl ey (j-i))
      (invariant_iter hd hl inv (0,1) (j-i)) (1,0) i θ 0 center
    simp only [coefficient, show ((dir ex)^[i] ((dir ey)^[j-i] l)) (θ,(0,0)) =
      ((dir ex)^[i] ((dir ey)^[j-i] l)) (0,(0,0)) from h]
  apply zero_layer_of_angular_mean hd hT center hf zero
  intro θ p
  have add (s : ℝ) := transverseTerm_add op hf hg (show (s,(0,0)) ∈ univ ×ˢ D from ⟨trivial,center⟩) j p
  simpa only [l,add,flat,Pi.zero_apply,add_zero] using eqn θ p

end
#print axioms zero_layer_of_invariant_sum
#print axioms angularMeanZero_transverse
#print axioms angularMeanZero_angular
#print axioms zero_layer_of_angular_mean
end QSR.TokamakTaylor
