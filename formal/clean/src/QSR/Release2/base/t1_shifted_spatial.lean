import QSR.Release2.base.t1_flat_mass
import QSR.Release2.base.t1_flat_gradient

/-! The same Cartesian gradient recovery for the ordinary logarithmic phase
and the three physical product phases. -/
noncomputable section
namespace T1PhysicalMode
open QSR.LocalJet QSR.Target QSR.TokamakRellich T1FlatGradient MeasureTheory Set Filter Matrix
open scoped Topology ContDiff
open private length_sq length_d length_cont from QSR.TokamakRadialPhase
open private integrate_near_test from QSR.TokamakRellich
open private grad_smooth from QSR.Release2.base.t1_flat_gradient
open private laplacian_smooth from QSR.Release2.base.t1_projection_strong

def rdist (o x : V) := cartLength (x-o)
def time (o x : V) := -Real.log (rdist o x)
def phi (sh : Bool) (m : ℕ) (A : ℝ) (o x : V) := phase sh m A (time o x)

theorem supported_integrable {u f : Scalar} (cu : HasCompactSupport u)
    (near : ∀ x ∈ tsupport u, ContinuousAt f x) (off : ∀ x ∉ tsupport u, f x = 0) :
    Integrable f := by
  apply integrate_near_test cu near
  intro x hx
  filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with y hy using off y hy

theorem multiply_punctured_test {u M : Scalar} {o : V} {R : ℝ} (test : TokamakPuncturedTest o R u)
    (sm : ∀ x ∈ tsupport u, ContDiffAt ℝ ∞ M x) :
    TokamakPuncturedTest o R (fun x => M x*u x) ∧ tsupport (fun x => M x*u x) ⊆ tsupport u := by
  have off {x : V} (hx : x ∉ tsupport u) : (fun y => M y*u y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change u y = 0 at hy
    simp [hy]
  have sub : tsupport (fun x => M x*u x) ⊆ tsupport u := fun _ h => by
    by_contra hn
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (off hn)) h
  have s : ContDiff ℝ ∞ (fun x => M x*u x) := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ tsupport u
    · exact (sm x hx).mul test.1.contDiffAt
    exact contDiffAt_const.congr_of_eventuallyEq (off hx)
  exact ⟨⟨s,test.2.1.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans test.2.2⟩,sub⟩

private theorem r_smooth {o x : V} (hr : 0 < rdist o x) : ContDiffAt ℝ ∞ (rdist o) x := by
  have pos : 0 < (x-o) ⬝ᵥ (x-o) := Real.sqrt_pos.mp hr
  have zz : ContDiffAt ℝ ∞ (fun z : V => z-o) x := contDiffAt_id.sub contDiffAt_const
  exact ((dotCLM.contDiff.contDiffAt.comp _ zz).clm_apply zz).sqrt pos.ne'

theorem phi_properties (sh : Bool) (m : ℕ) {A : ℝ} (amp : 0 ≤ A) {o x : V} (hr : 0 < rdist o x) :
    ContDiffAt ℝ ∞ (phi sh m A o) x ∧
      grad (phi sh m A o) x = (-(slope sh m A (time o x)-1)/(rdist o x)^2) • (x-o) := by
  let p := slope sh m A (time o x)
  let t := time o x
  let r := rdist o x
  have ws := weight_derivatives sh m amp
  have ts : ContDiffAt ℝ ∞ (time o) x := ((r_smooth hr).log hr.ne').neg
  have ps : ContDiff ℝ ∞ (phase sh m A) := ws.1.sub contDiff_id
  refine ⟨ps.contDiffAt.comp x ts,?_⟩
  have td := ((length_d o x hr).log hr.ne').neg
  have pd : HasDerivAt (phase sh m A) (p-1) t := (ws.2 t).1.sub (hasDerivAt_id t)
  have dd := (pd.comp_hasFDerivAt x td).fderiv
  simp only [Function.comp_def] at dd
  ext i
  change fderiv ℝ (fun y => phase sh m A (-Real.log (cartLength (y-o)))) x (basisVec i) = _
  rw [dd]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul,
    dotCLM]
  change (p-1)* -(r⁻¹*(r⁻¹*((x-o) ⬝ᵥ basisVec i))) = (-(p-1)/r^2)*(x-o) i
  simp only [basisVec,dotProduct_single,mul_one]
  ring

theorem model_support_slopes (sh : Bool) {N m : ℕ} (large : 3 ≤ N) (index : N+1 ≤ m)
    {A R : ℝ} (amp : 0 ≤ A) (cap : A*R ≤ (N:ℝ)/4) {o x : V}
    (hr : 0 < rdist o x) (small : rdist o x < R) :
    let s := slope sh m A (time o x)-1
    0 ≤ A*rdist o x ∧ 1 ≤ s ∧ A*rdist o x ≤ s := by
  intro s
  have h1 : h A (time o x) = A*rdist o x := by simp [h,time,Real.exp_log hr]
  have hg : 0 ≤ A*rdist o x := mul_nonneg amp hr.le
  have bound := (mul_le_mul_of_nonneg_left small.le amp).trans cap
  have nn : (3:ℝ) ≤ N := by exact_mod_cast large
  have mm : (N:ℝ)+1 ≤ m := by exact_mod_cast index
  have frac : A*rdist o x/(2*(1+A*rdist o x)) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine ⟨hg,?_⟩
  cases sh <;> simp only [s,slope,Bool.false_eq_true,if_false,if_true,T1ShiftedMode.slope] <;>
    rw [h1] <;> constructor <;> linarith

private theorem lap_off {u : Scalar} {x : V} (hx : x ∉ tsupport u) : tokamakLaplacian u x = 0 := by
  have d : fderiv ℝ u =ᶠ[𝓝 x] 0 := by simpa using (not_mem_tsupport_iff_eventuallyEq.mp hx).fderiv (𝕜 := ℝ)
  simp [tokamakLaplacian,d.fderiv_eq (𝕜 := ℝ)]

private theorem grad_off {u : Scalar} {x : V} (hx : x ∉ tsupport u) : grad u x = 0 := by
  ext i
  simp [grad,(not_mem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq (𝕜 := ℝ)]

private theorem dot_cont {v : Field} {x : V} (sm : ContinuousAt v x) :
    ContinuousAt (fun y => v y ⬝ᵥ v y) x := ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id).continuousAt.comp sm

private theorem radial_sum_smooth {A : ℝ} {o x : V} (hr : 0 < rdist o x) :
    ContDiffAt ℝ ∞ (radialSum 1 A o) x :=
  (contDiffAt_const.add (contDiffAt_const.mul (r_smooth hr))).div ((r_smooth hr).pow 2) (pow_ne_zero 2 hr.ne')

/-- Zeroth and first-order recovery on the true raw Cartesian test for every
ordinary or shifted phase. The constants do not depend on the inner support. -/
theorem physical_flat_gradient (sh : Bool) {N m : ℕ} (large : 3 ≤ N) (index : N+1 ≤ m)
    {A R : ℝ} (amp : 0 ≤ A) (rp : 0 < R) (cap : A*R ≤ (N:ℝ)/4)
    {u : Scalar} {o : V} (test : TokamakPuncturedTest o R u) :
    let φ := phi sh m A o
    let μ := radialSum 1 A o
    let w := fun x => Real.exp (φ x)*u x
    let Z := fun x => μ x*(grad φ x ⬝ᵥ grad φ x)*(w x)^2
    let F := fun x => Real.exp (φ x)*tokamakLaplacian u x
    (∫ x, Z x) ≤ 16*(∫ x, (F x)^2) ∧
    (∫ x, μ x*(Real.exp (φ x))^2*(grad u x ⬝ᵥ grad u x)) ≤ 193*(∫ x, (F x)^2) := by
  intro φ μ w Z F
  let G := fun x => μ x*(grad w x ⬝ᵥ grad w x)
  let p := fun x => slope sh m A (time o x)
  let r := rdist o
  let M := fun x => (1+h A (time o x))*(p x)^2*(w x)^2/(16*(r x)^4)
  have pos (x) (hx : x ∈ tsupport u) : 0 < r x := (test.2.2 hx).1
  have sf (x) (hx : x ∈ tsupport u) : ContDiffAt ℝ ∞ φ x := (phi_properties sh m amp (pos x hx)).1
  have hw := multiply_punctured_test (M:=fun x => Real.exp (φ x)) test (fun x hx => (sf x hx).exp)
  have wtest : TokamakPuncturedTest o R w := hw.1
  have sub : tsupport w ⊆ tsupport u := hw.2
  have params (x) (hx : x ∈ tsupport u) := model_support_slopes sh large index amp cap (pos x hx) (test.2.2 hx).2
  have gradφ (x) (hx : x ∈ tsupport u) : grad φ x = (-(p x-1)/(r x)^2) • (x-o) :=
    (phi_properties sh m amp (pos x hx)).2
  have hm (x) (hx : x ∈ tsupport u) : ContDiffAt ℝ ∞ μ x := radial_sum_smooth (pos x hx)
  have w0 (x) (hx : x ∉ tsupport u) : w x = 0 := by simp [w,image_eq_zero_of_nmem_tsupport hx]
  have mu_pos (x : V) : 0 ≤ μ x := by
    dsimp [μ,radialSum]
    have hr := Real.sqrt_nonneg ((x-o) ⬝ᵥ (x-o))
    exact div_nonneg (add_nonneg zero_le_one (mul_nonneg amp hr)) (sq_nonneg _)
  have zi : Integrable Z := supported_integrable test.2.1 (fun x hx =>
    (((hm x hx).continuousAt.mul (dot_cont (grad_smooth (sf x hx)).continuousAt)).mul
      (wtest.1.continuous.continuousAt.pow 2))) (fun x hx => by simp [Z,w0 x hx])
  have gi : Integrable G := supported_integrable test.2.1 (fun x hx =>
    (hm x hx).continuousAt.mul (dot_cont (grad_smooth wtest.1.contDiffAt).continuousAt))
    (fun x hx => by simp [G,grad_off (fun h => hx (sub h))])
  have mi : Integrable M := by
    apply supported_integrable test.2.1
    · intro x hx
      have hr := pos x hx
      have tc : ContinuousAt (time o) x := ((length_cont o).continuousAt.log hr.ne').neg
      have pc : ContinuousAt p x := (weight_derivatives sh m amp).2 (time o x) |>.2.continuousAt.comp tc
      have hc : Continuous (h A) := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
      have c1 : ContinuousAt (fun y => 1+h A (time o y)) x := continuousAt_const.add (hc.continuousAt.comp tc)
      exact (((c1.mul (pc.pow 2)).mul (wtest.1.continuous.continuousAt.pow 2)).div
        (continuousAt_const.mul ((length_cont o).continuousAt.pow 4)) (by positivity : 16*(r x)^4≠0))
    · intro x hx
      simp [M,w0 x hx]
  have nn : (N:ℝ)+1 ≤ m := by exact_mod_cast index
  have mass := punctured_flat_mass sh (show 3≤m by omega) amp rp (show A*R ≤ (m:ℝ)/2 by linarith) test
  change (∫ x, M x) ≤ ∫ x, (F x)^2 at mass
  have mz : (∫ x, Z x) ≤ 16*(∫ x, M x) := by
    rw [← integral_const_mul]
    apply integral_mono zi (mi.const_mul 16)
    intro x
    by_cases hx : x ∈ tsupport u
    · have hr := pos x hx
      have small := params x hx
      have sp : 1 ≤ p x-1 := small.2.1
      have sq : (p x-1)^2 ≤ (p x)^2 := by nlinarith
      have ht : h A (time o x) = A*r x := by simp [h,time,r,Real.exp_log hr]
      have g2 : grad φ x ⬝ᵥ grad φ x = (p x-1)^2/(r x)^2 := by
        rw [gradφ x hx]
        simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← length_sq]
        change _*((_)*((r x)^2)) = _
        field_simp [hr.ne']
        ring
      change (1+A*r x)/(r x)^2 * (grad φ x ⬝ᵥ grad φ x)*(w x)^2 ≤ 16*M x
      dsimp only [M]; rw [g2,ht]
      have v := mul_le_mul_of_nonneg_right sq (show 0≤(1+A*r x)*(w x)^2 by positivity)
      convert div_le_div_of_nonneg_right v (pow_nonneg hr.le 4) using 1 <;> field_simp [hr.ne'] <;> ring
    · simp [Z,M,w0 x hx]
  have zbound := mz.trans (mul_le_mul_of_nonneg_left mass (by norm_num))
  have funEq : (fun y => Real.exp (-φ y)*w y) = u := by
    ext y
    simp [w,← mul_assoc,← Real.exp_add]
  have F_eq (x : V) : flatConjugate φ w x = F x := by
    by_cases hx : x ∈ tsupport u
    · simpa [F,funEq] using (actual_flat_conjugate (sf x hx) wtest.1.contDiffAt).symm
    · have no : x ∉ tsupport w := fun h => hx (sub h)
      have ev : grad w =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds no] with y hy using grad_off hy
      simp [F,flatConjugate,div,fieldJet,Matrix.trace,Matrix.diag,ev.fderiv_eq (𝕜:=ℝ),
        grad_off no,w0 x hx,lap_off hx]
  have gbound := gradient_from_mass (φ:=φ) wtest.2.1 wtest.1
    (fun x hx => ⟨hm x (sub hx),sf x (sub hx)⟩) (fun x hx => ⟨pos x (sub hx),(params x (sub hx)).1,
      p x-1,(params x (sub hx)).2.1,(params x (sub hx)).2.2,gradφ x (sub hx)⟩)
  change (∫ x, G x) ≤ 5*(∫ x, Z x)+(1/2)*(∫ x, (flatConjugate φ w x)^2) at gbound
  simp_rw [F_eq] at gbound
  refine ⟨zbound,?_⟩
  have cmp : (∫ x, μ x*(Real.exp (φ x))^2*(grad u x ⬝ᵥ grad u x)) ≤ ∫ x, 2*(G x+Z x) := by
    apply integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg (mul_nonneg (mu_pos x) (sq_nonneg _)) (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
      ((gi.add zi).const_mul 2)
    apply ae_of_all
    intro x
    by_cases hx : x ∈ tsupport u
    · have mulGrad (i : Fin 3) : grad w x i = Real.exp (φ x)*grad u x i+w x*grad φ x i := by
        have d := (((sf x hx).differentiableAt (by simp)).hasFDerivAt.exp.mul
          (test.1.differentiable (by simp) x).hasFDerivAt).fderiv
        change fderiv ℝ w x (basisVec i) = _
        rw [d]
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
        change _ = _ * fderiv ℝ u x (basisVec i) + (_*_) * fderiv ℝ φ x (basisVec i)
        ring
      have sq (i : Fin 3) : (Real.exp (φ x)*grad u x i)^2 ≤
          2*((grad w x i)^2+((w x)*grad φ x i)^2) := by
        rw [mulGrad]
        nlinarith only [sq_nonneg (Real.exp (φ x)*grad u x i + 2*(w x*grad φ x i))]
      have sb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => sq i)
      dsimp only [G,Z]
      simp only [Pi.add_apply,dotProduct,Fin.sum_univ_three] at sb ⊢
      nlinarith only [mul_le_mul_of_nonneg_left sb (mu_pos x)]
    · simp [G,Z,grad_off hx,grad_off (fun h => hx (sub h)),w0 x hx]
  rw [integral_const_mul,integral_add gi zi] at cmp
  linarith only [cmp,gbound,zbound]

#print axioms physical_flat_gradient
#print axioms supported_integrable
#print axioms multiply_punctured_test
#print axioms phi_properties
#print axioms model_support_slopes
end T1PhysicalMode
