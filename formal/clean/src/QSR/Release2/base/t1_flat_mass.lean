import QSR.Release2.base.t1_mode_transfer
import QSR.Release2.base.t1_projection_parseval
import QSR.TokamakModelCriterion

/-! A uniform three-dimensional mass gain for the flat factor, at an arbitrary
centre, for every smooth compact test in the punctured ball. -/
noncomputable section
namespace T1PhysicalMode
open QSR.LocalJet QSR.Target QSR.TokamakRellich MeasureTheory Set Filter Function
open scoped ContDiff Topology

/-- Physical phase after removing the radial density shift. -/
def phase (shift : Bool) (m : ℕ) (A t : ℝ) := K shift m A t - t

private theorem mass_origin (shift : Bool) {m : ℕ} (num : 3 ≤ m)
    {A R : ℝ} (amp : 0 ≤ A) (rp : 0 < R) (cap : A*R ≤ (m:ℝ)/2)
    {u : Scalar} (cu : HasCompactSupport u) (su : ContDiff ℝ ∞ u)
    (supp : ∀ x ∈ tsupport u, 0 < cartLength x ∧ cartLength x < R) :
    let t := fun x : V => -Real.log (cartLength x)
    (∫ x : V, (1+h A (t x))*(slope shift m A (t x))^2*
        (Real.exp (phase shift m A (t x))*u x)^2/(16*(cartLength x)^4)) ≤
      ∫ x : V, (Real.exp (phase shift m A (t x))*tokamakLaplacian u x)^2 := by
  have ws := weight_derivatives shift m amp
  have pos (x : V) (hx : x ∈ tsupport u) := Real.sqrt_pos.mp (supp x hx).1
  have hc : Continuous (h A) := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have pn (t : ℝ) : 0 ≤ 1+h A t := by dsimp [h]; positivity
  apply T1Projection.shifted_physical_laplacian_of_modes su cu pos (ws.1.continuous.sub continuous_id)
    (continuous_iff_continuousAt.mpr fun t => (ws.2 t).2.continuousAt) hc pn
  intro n P hom harm
  have bound := physical_projection_mode shift num amp rp cap hom harm cu su supp
  convert bound using 1 <;> apply integral_congr_ae <;> filter_upwards with t <;>
    dsimp only [modeB,modeC,angular,radius,phase,id_eq] <;> rw [sub_add_cancel] <;> ring

private theorem lap_translate (o x : V) (u : Scalar) :
    tokamakLaplacian (fun y => u (y+o)) x = tokamakLaplacian u (x+o) := by
  have d : fderiv ℝ (fun y => u (y+o)) = fun y => fderiv ℝ u (y+o) :=
    funext fun _ => fderiv_comp_add_right _
  simp only [tokamakLaplacian,d,fderiv_comp_add_right]

/-- The centre can be any physical axis point. The test class is precisely the
test class used by the fourth-order scalar Carleman statement. -/
theorem punctured_flat_mass (shift : Bool) {m : ℕ} (num : 3 ≤ m)
    {A R : ℝ} (amp : 0 ≤ A) (rp : 0 < R) (cap : A*R ≤ (m:ℝ)/2)
    {u : Scalar} {o : V} (test : TokamakPuncturedTest o R u) :
    let r := fun x : V => cartLength (x-o)
    let t := fun x : V => -Real.log (r x)
    (∫ x : V, (1+h A (t x))*(slope shift m A (t x))^2*
        (Real.exp (phase shift m A (t x))*u x)^2/(16*(r x)^4)) ≤
      ∫ x : V, (Real.exp (phase shift m A (t x))*tokamakLaplacian u x)^2 := by
  intro r t
  let v := fun y : V => u (y+o)
  have sv : ContDiff ℝ ∞ v := test.1.comp (contDiff_id.add contDiff_const)
  have tr {y : V} (hy : y ∈ tsupport v) : y+o ∈ tsupport u := by
    by_contra no
    have z := (not_mem_tsupport_iff_eventuallyEq.mp no).comp_tendsto
      ((continuous_id.add continuous_const).continuousAt (x := y))
    exact (not_mem_tsupport_iff_eventuallyEq.mpr z) hy
  have D := test.2.1.image (f := fun x : V => x-o) (continuous_id.sub continuous_const)
  have cv : HasCompactSupport v := D.of_isClosed_subset (isClosed_tsupport _) (fun y hy =>
    ⟨y+o,tr hy,add_sub_cancel_right y o⟩)
  have support (y : V) (hy : y ∈ tsupport v) : 0<cartLength y ∧ cartLength y<R := by
    simpa using test.2.2 (tr hy)
  have result := mass_origin shift num amp rp cap cv sv support
  rw [← integral_add_right_eq_self (fun x : V => (1+h A (t x))*(slope shift m A (t x))^2*
        (Real.exp (phase shift m A (t x))*u x)^2/(16*(r x)^4)) o,
      ← integral_add_right_eq_self (fun x : V =>
        (Real.exp (phase shift m A (t x))*tokamakLaplacian u x)^2) o]
  simpa only [v,r,t,add_sub_cancel_right,lap_translate] using result

open private integrate_near_test from QSR.TokamakRellich
open private length_cont from QSR.TokamakRadialPhase

/-- Keep the same gain for the original model and each of the three
product phases, with a constant independent of the integer parameter. -/
theorem uniform_flat_mass (shift : Bool) {N m : ℕ} (num : 3 ≤ N) (offset : N ≤ m)
    {A R : ℝ} (amp : 0 ≤ A) (rp : 0 < R) (cap : A*R ≤ (N:ℝ)/4)
    {u : Scalar} {o : V} (test : TokamakPuncturedTest o R u) :
    let r := fun x : V => cartLength (x-o)
    let t := fun x : V => -Real.log (r x)
    (∫ x : V, (1+h A (t x))*(N:ℝ)^2*
        (Real.exp (phase shift m A (t x))*u x)^2/(64*(r x)^4)) ≤
      ∫ x : V, (Real.exp (phase shift m A (t x))*tokamakLaplacian u x)^2 := by
  intro r t
  let W := fun x : V => Real.exp (phase shift m A (t x))*u x
  let F := fun x : V => (1+h A (t x))*(slope shift m A (t x))^2*(W x)^2/(16*(r x)^4)
  have ge : (N:ℝ) ≤ m := by exact_mod_cast offset
  have three : (3:ℝ) ≤ N := by exact_mod_cast num
  have pn (x : V) : 0 ≤ h A (t x) := mul_nonneg amp (Real.exp_pos _).le
  have ws := weight_derivatives shift m amp
  have sc : Continuous (slope shift m A) := continuous_iff_continuousAt.mpr fun y => (ws.2 y).2.continuousAt
  have hc : Continuous (h A) := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have pc : Continuous (phase shift m A) := ws.1.continuous.sub continuous_id
  have rc : Continuous r := length_cont o
  have fi : Integrable F := by
    apply integrate_near_test test.2.1
    · intro x hx
      have pos := (test.2.2 hx).1
      have tc : ContinuousAt t x := (rc.continuousAt.log pos.ne').neg
      change 0 < r x at pos
      have nn : 16*(r x)^4 ≠ 0 := by positivity
      have one : ContinuousAt (fun y => 1+h A (t y)) x := continuousAt_const.add (hc.continuousAt.comp tc)
      have wc : ContinuousAt W x := (pc.continuousAt.comp tc).rexp.mul test.1.continuous.continuousAt
      exact ((one.mul ((sc.continuousAt.comp tc).pow 2)).mul (wc.pow 2)).div
        (continuousAt_const.mul (rc.continuousAt.pow 4)) nn
    · intro x hx
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change u y = 0 at hy
      simp [F,W,hy]
  apply le_trans _ (punctured_flat_mass shift (num.trans offset) amp rp (by linarith) test)
  apply integral_mono_of_nonneg (ae_of_all _ fun x => by
    have hp := pn x
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) _))) fi
  apply ae_of_all
  intro x
  by_cases hx : x ∈ tsupport u
  · obtain ⟨hp,hr⟩ := test.2.2 hx
    change 0 < r x at hp
    change r x < R at hr
    have ht : h A (t x) = A*r x := by simp [h,t,Real.exp_log hp]
    have small : h A (t x) ≤ (N:ℝ)/4 := ht.le.trans ((mul_le_mul_of_nonneg_left hr.le amp).trans cap)
    have frac : h A (t x)/(2*(1+h A (t x))) ≤ 1/2 := by
      apply (div_le_iff₀ (by have hx := pn x; positivity)).mpr
      linarith
    have lower : (N:ℝ)/2 ≤ slope shift m A (t x) := by
      cases shift <;> simp only [slope,Bool.false_eq_true,if_false,if_true,T1ShiftedMode.slope] <;> linarith
    have sq := sq_le_sq' (by linarith : -slope shift m A (t x) ≤ (N:ℝ)/2) lower
    dsimp only [F,W]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hz : 0 ≤ (1+h A (t x))*(Real.exp (phase shift m A (t x))*u x)^2*(r x)^4 := by have hx := pn x; positivity
    nlinarith only [mul_le_mul_of_nonneg_right sq hz]
  · simp [F,W,image_eq_zero_of_nmem_tsupport hx]

theorem phase_model (N : ℕ) (A t : ℝ) :
    phase false (N+1) A t = logProfile ((N:ℝ)+1/4) A t := by
  simp [phase,K,logProfile,h]
  ring

theorem phase_model_shift (N : ℕ) (j : Fin 3) (A t : ℝ) :
    phase true (N+(2-j.val)+1) A t =
      logProfile ((N:ℝ)+1/4) A t+(2-(j.val:ℝ))*t+Real.log (1+h A t)/2 := by
  have b : j.val ≤ 2 := by omega
  push_cast [phase,K,logProfile,Nat.cast_sub b]
  simp only [if_true,h]
  ring

#print axioms punctured_flat_mass
#print axioms uniform_flat_mass
#print axioms phase_model
#print axioms phase_model_shift
end T1PhysicalMode
