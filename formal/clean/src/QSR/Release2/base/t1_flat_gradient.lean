import QSR.TokamakHessianEnergy
import QSR.TokamakRellichMultiplier

/-! Weighted physical gradient recovery for an arbitrary flat-factor test.
The integrated identity allows the scalar weights to be singular off support. -/
noncomputable section
namespace T1FlatGradient
open QSR.LocalJet QSR.Target QSR.TokamakRellich MeasureTheory Filter Matrix Set
open scoped Topology ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private div_add div_smooth integral_div_zero integrate_near_test from QSR.TokamakRellich

def probe (μ φ w : Scalar) (x : V) : V :=
  (μ x*w x) • grad w x + (-((w x)^2)) • ((1/2:ℝ) • grad μ x + μ x • grad φ x)

def flatConjugate (φ w : Scalar) (x : V) :=
  div (grad w) x - 2*(grad φ x ⬝ᵥ grad w x) + ((grad φ x ⬝ᵥ grad φ x)-div (grad φ) x)*w x

def mass (μ φ : Scalar) (x : V) :=
  div (grad μ) x/2 + grad φ x ⬝ᵥ grad μ x + μ x*(grad φ x ⬝ᵥ grad φ x)

private theorem grad_smooth {f : Scalar} {x : V} (s : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (grad f) x :=
  coordGradient.contDiff.contDiffAt.comp x (s.fderiv_right (by simp))

private theorem div_gradient_laplacian {w : Scalar} {x : V} (sw : ContDiffAt ℝ ∞ w x) :
    div (grad w) x = tokamakLaplacian w x := by
  have d := (sw.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have g : fderiv ℝ (grad w) x = coordGradient.comp (fderiv ℝ (fderiv ℝ w) x) :=
    (coordGradient.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  change (∑ i : Fin 3, fderiv ℝ (grad w) x (basisVec i) i) = _
  simp only [g]
  rfl

theorem actual_flat_conjugate {φ w : Scalar} {x : V} (sf : ContDiffAt ℝ ∞ φ x) (sw : ContDiffAt ℝ ∞ w x) :
    Real.exp (φ x)*tokamakLaplacian (fun y => Real.exp (-φ y)*w y) x = flatConjugate φ w x := by
  have su := sf.neg.exp.mul sw
  have e := exponential_conjugation (A:=fun _ => 1) (differentiableAt_const _) (Matrix.isSymm_one) sf sw
  have fx (f : Scalar) : flux (fun _ => 1) f = grad f := by funext y; simp [flux]
  simp only [symPart,skewPart,energy,fx] at e
  rw [← div_gradient_laplacian su,e]
  dsimp [flatConjugate]
  ring

private theorem div_scalar {c : Scalar} {F : Field} {x : V} (dc : DifferentiableAt ℝ c x)
    (df : DifferentiableAt ℝ F x) : div (fun y => c y • F y) x = fderiv ℝ c x (F x) + c x*div F x :=
  QSR.VacuumRank.div_smul dc df

theorem flat_gradient_density {μ φ w : Scalar} {x : V} (sm : ContDiffAt ℝ ∞ μ x)
    (sf : ContDiffAt ℝ ∞ φ x) (sw : ContDiffAt ℝ ∞ w x) :
    div (probe μ φ w) x = μ x*w x*flatConjugate φ w x + μ x*(grad w x ⬝ᵥ grad w x) - mass μ φ x*(w x)^2 := by
  let X := grad w
  let G := grad μ
  let b := grad φ
  let A := fun y => (1/2:ℝ) • G y + μ y • b y
  let U := fun y => μ y*w y
  let c := fun y => -(w y)^2
  have hm := sm.differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
  have hw := sw.differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
  have dX : DifferentiableAt ℝ X x := (grad_smooth sw).differentiableAt (by simp)
  have db : DifferentiableAt ℝ b x := (grad_smooth sf).differentiableAt (by simp)
  have dG : DifferentiableAt ℝ G x := (grad_smooth sm).differentiableAt (by simp)
  have dA : DifferentiableAt ℝ A x := (dG.const_smul (1/2:ℝ)).add (hm.smul db)
  have dU : DifferentiableAt ℝ U x := hm.mul hw
  have dc : DifferentiableAt ℝ c x := (hw.pow 2).neg
  have h1 : div A x = (1/2:ℝ)*div G x + b x ⬝ᵥ G x + μ x*div b x := by
    rw [show A = (fun y => (fun _ : V => (1/2:ℝ)) y • G y + μ y • b y) from rfl,
      div_add (dG.const_smul _) (hm.smul db),div_scalar (differentiableAt_const (1/2:ℝ)) dG,
      div_scalar hm db,← eval_grad μ x (b x)]
    simp [G]; ring
  have du : fderiv ℝ U x (X x) = μ x*(X x ⬝ᵥ X x) + w x*(X x ⬝ᵥ G x) := by
    rw [show U = (fun y => μ y*w y) from rfl,(hm.hasFDerivAt.mul hw.hasFDerivAt).fderiv]
    simp [X,G,eval_grad]
  have dcc : fderiv ℝ c x (A x) = -2*w x*(A x ⬝ᵥ X x) := by
    rw [show c = (fun y => -(w y)^2) from rfl, show (fun y => -(w y)^2) = (fun y => -(w y*w y)) from funext fun _ => by ring,
      (hw.hasFDerivAt.mul hw.hasFDerivAt).neg.fderiv]
    simp [X,eval_grad]; ring
  change div (fun y => U y • X y + c y • A y) x = _
  rw [div_add (dU.smul dX) (dc.smul dA),div_scalar dU dX,div_scalar dc dA,du,dcc,h1]
  dsimp only [U,c,A,X,G,b,flatConjugate,mass]
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [dotProduct_comm (grad μ x) (grad w x)]
  ring

/-- Actual physical Lebesgue integral for a compactly supported smooth test
and two multipliers smooth only on its closed support. -/
theorem flat_gradient_integrated {μ φ w : Scalar} (cw : HasCompactSupport w) (sw : ContDiff ℝ ∞ w)
    (weights : ∀ x ∈ tsupport w, ContDiffAt ℝ ∞ μ x ∧ ContDiffAt ℝ ∞ φ x) :
    (∫ x, μ x*w x*flatConjugate φ w x + μ x*(grad w x ⬝ᵥ grad w x) - mass μ φ x*(w x)^2) = 0 := by
  let F := probe μ φ w
  have zero {x : V} (outside : x ∉ tsupport w) : F =ᶠ[𝓝 x] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp outside] with y hy
    simp [F,probe,hy]
  have smooth : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ tsupport w
    · obtain ⟨hm,hf⟩ := weights x hx
      exact ((hm.mul sw.contDiffAt).smul (grad_smooth sw.contDiffAt)).add
        (((sw.contDiffAt.pow 2).neg).smul (((grad_smooth hm).const_smul _).add (hm.smul (grad_smooth hf))))
    exact contDiffAt_const.congr_of_eventuallyEq (zero hx)
  have support : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact cw fun x h => by
    by_contra outside
    exact h (zero outside).self_of_nhds
  have eqn : ∀ x, div F x = μ x*w x*flatConjugate φ w x + μ x*(grad w x ⬝ᵥ grad w x) - mass μ φ x*(w x)^2 := by
    intro x
    by_cases inside : x ∈ tsupport w
    · exact flat_gradient_density (weights x inside).1 (weights x inside).2 sw.contDiffAt
    have wz := not_mem_tsupport_iff_eventuallyEq.mp inside
    have gx : grad w x = 0 := by ext j; simp [grad,wz.fderiv_eq (𝕜:=ℝ)]
    simp [wz.self_of_nhds,gx,div,fieldJet,Matrix.trace,Matrix.diag,(zero inside).fderiv_eq (𝕜:=ℝ)]
  exact (integral_congr_ae (ae_of_all _ fun x => (eqn x).symm)).trans (integral_div_zero smooth support)

/-- The original Cartesian Laplacian on the true conjugated test occurs
directly in the gradient identity. No regularity at the removed point. -/
theorem flat_gradient_physical {μ φ w : Scalar} (cw : HasCompactSupport w) (sw : ContDiff ℝ ∞ w)
    (weights : ∀ x ∈ tsupport w, ContDiffAt ℝ ∞ μ x ∧ ContDiffAt ℝ ∞ φ x) :
    (∫ x, μ x*w x*(Real.exp (φ x)*tokamakLaplacian (fun y => Real.exp (-φ y)*w y) x) +
      μ x*(grad w x ⬝ᵥ grad w x)-mass μ φ x*(w x)^2) = 0 := by
  refine (integral_congr_ae (ae_of_all _ (fun x => ?_))).trans (flat_gradient_integrated cw sw weights)
  by_cases h : x ∈ tsupport w
  · rw [actual_flat_conjugate (weights x h).2 sw.contDiffAt]
  · simp [(not_mem_tsupport_iff_eventuallyEq.mp h).self_of_nhds]

/-- Dimensionless constants for converting the exact radial gradient identity
to its positive lower-order companion. Here s is the radial slope. -/
theorem radial_recovery_constants {s h : ℝ} (hs : 1 ≤ s) (hh : 0 ≤ h) (cap : h ≤ s) :
    1+s*(2+h)+(1+h)*s^2 ≤ 4*(1+h)*s^2 ∧ (1+h)^2 ≤ 2*(1+h)*s^2 := by
  have hp : 1 ≤ s^2 := by nlinarith only [hs,sq_nonneg (s-1)]
  have sp : 0 ≤ s := zero_le_one.trans hs
  have s2 : s ≤ s^2 := by nlinarith only [hs,sq_nonneg (s-1)]
  constructor
  · nlinarith only [hp,s2,mul_le_mul_of_nonneg_right s2 hh,mul_nonneg hh (sq_nonneg s)]
  · have g : 1+h ≤ 2*s^2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ 1+h by linarith)]

open private length_d length_cont length_sq from QSR.TokamakRadialPhase

private theorem mu_grad (k : ℝ) (o x : V) (hr : 0 < cartLength (x-o)) :
    let r := cartLength (x-o)
    grad (radialSum 1 k o) x = (-(2+k*r)/r^4) • (x-o) := by
  intro r
  have q : HasDerivAt (fun t : ℝ => (1+k*t)/t^2) (-(2+k*r)/r^3) r := by
    have d := (((hasDerivAt_id r).const_mul k).const_add 1).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr.ne')
    convert d using 1
    dsimp
    field_simp [show r ≠ 0 from hr.ne']; ring
  have der := q.comp_hasFDerivAt x (length_d o x hr)
  ext i
  change fderiv ℝ ((fun t : ℝ => (1+k*t)/t^2) ∘ (fun y => cartLength (y-o))) x (basisVec i) = _
  rw [der.fderiv]
  change (-(2+k*r)/r^3)*(r⁻¹*((x-o) ⬝ᵥ basisVec i)) = (-(2+k*r)/r^4)*(x-o) i
  rw [basisVec,dotProduct_single,mul_one]
  ring

theorem physical_mu_laplacian (k : ℝ) (o x : V) (hr : 0 < cartLength (x-o)) :
    div (grad (radialSum 1 k o)) x = 2/(cartLength (x-o))^4 := by
  let r := cartLength (x-o)
  let c := fun y : V => -(2+k*cartLength (y-o))/(cartLength (y-o))^4
  let z := fun y : V => y-o
  have near : grad (radialSum 1 k o) =ᶠ[𝓝 x] fun y => c y • z y := by
    filter_upwards [(length_cont o).continuousAt.eventually (Ioi_mem_nhds hr)] with y hy using mu_grad k o y hy
  have d : HasDerivAt (fun t : ℝ => -(2+k*t)/t^4) ((8+3*k*r)/r^5) r := by
    have e := ((((hasDerivAt_id r).const_mul k).const_add 2).neg).div ((hasDerivAt_id r).pow 4) (pow_ne_zero 4 hr.ne')
    convert e using 1
    dsimp
    field_simp [show r ≠ 0 from hr.ne']; ring
  have dd := d.comp_hasFDerivAt x (length_d o x hr)
  have dz : HasFDerivAt z (ContinuousLinearMap.id ℝ V) x := (hasFDerivAt_id x).sub_const o
  have tr : div z x = 3 := by
    simp [div,fieldJet,Matrix.trace,Matrix.diag,dz.fderiv,basisVec,Fin.sum_univ_three]
  rw [show div (grad (radialSum 1 k o)) x = div (fun y => c y • z y) x from
    (by change (∑ i : Fin 3, fderiv ℝ (grad (radialSum 1 k o)) x (basisVec i) i) = (∑ i : Fin 3, fderiv ℝ (fun y => c y • z y) x (basisVec i) i); rw [near.fderiv_eq (𝕜:=ℝ)]), div_scalar (show DifferentiableAt ℝ c x from dd.differentiableAt) dz.differentiableAt,tr]
  have co : fderiv ℝ c x (z x) = ((8+3*k*r)/r^5)*(r⁻¹*((x-o) ⬝ᵥ (x-o))) := by
    change fderiv ℝ ((fun t : ℝ => -(2+k*t)/t^4) ∘ (fun y => cartLength (y-o))) x (z x) = _
    rw [dd.fderiv]; rfl
  rw [co,← length_sq]
  change (8+3*k*r)/r^5*(r⁻¹*r^2)+(-(2+k*r)/r^4)*3 = 2/r^4
  field_simp [show r ≠ 0 from hr.ne']; ring

/-- Exact three-dimensional radial mass for every radial gradient with
the stated slope. This also applies to the shifted flat inner phases. -/
theorem radial_gradient_mass {φ : Scalar} (k s : ℝ) (o x : V) (hr : 0 < cartLength (x-o))
    (radial : grad φ x = (-s/(cartLength (x-o))^2) • (x-o)) :
    let r := cartLength (x-o)
    let h := k*r
    mass (radialSum 1 k o) φ x = (1+s*(2+h)+(1+h)*s^2)/r^4 := by
  intro r h
  rw [mass,physical_mu_laplacian k o x hr,mu_grad k o x hr,radial]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← length_sq]
  change (2/r^4)/2 + (-(2+h)/r^4)*((-s/r^2)*r^2) + ((1+h)/r^2)*((-s/r^2)*((-s/r^2)*r^2)) = _
  field_simp [show r ≠ 0 from hr.ne']; ring

/-- The first-order term is recovered from the zero-order mass and the
physical flat operator with constants independent of the support radius. -/
theorem gradient_from_mass {w φ : Scalar} {o : V} {k : ℝ}
    (cw : HasCompactSupport w) (sw : ContDiff ℝ ∞ w)
    (weights : ∀ x ∈ tsupport w, ContDiffAt ℝ ∞ (radialSum 1 k o) x ∧ ContDiffAt ℝ ∞ φ x)
    (radial : ∀ x ∈ tsupport w, let r := cartLength (x-o)
      0 < r ∧ 0 ≤ k*r ∧ ∃ s : ℝ, 1 ≤ s ∧ k*r ≤ s ∧ grad φ x = (-s/r^2) • (x-o)) :
    let μ := radialSum 1 k o
    let F := flatConjugate φ w
    let E := fun x => μ x*(grad w x ⬝ᵥ grad w x)
    let Z := fun x => μ x*(grad φ x ⬝ᵥ grad φ x)*(w x)^2
    (∫ x, E x) ≤ 5*(∫ x, Z x)+(1/2)*(∫ x, (F x)^2) := by
  intro μ F E Z
  let D := fun x => μ x*w x*F x+E x-mass μ φ x*(w x)^2
  have zero : (∫ x, D x) = 0 := flat_gradient_integrated cw sw weights
  have vanish {x : V} (hx : x ∉ tsupport w) : w x = 0 ∧ grad w x = 0 ∧ F x = 0 := by
    have eq := not_mem_tsupport_iff_eventuallyEq.mp hx
    have gz : grad w =ᶠ[𝓝 x] 0 := by
      filter_upwards [eq.fderiv (𝕜:=ℝ)] with y d
      ext i; simp [grad,d]
    have dx : div (grad w) x = 0 := by
      change (∑ i : Fin 3, fderiv ℝ (grad w) x (basisVec i) i) = 0
      simp [gz.fderiv_eq (𝕜:=ℝ)]
    exact ⟨eq.self_of_nhds,gz.self_of_nhds,by simp [F,flatConjugate,dx,gz.self_of_nhds,eq.self_of_nhds]⟩
  have reg {x : V} (hx : x ∈ tsupport w) :
      ContinuousAt E x ∧ ContinuousAt Z x ∧ ContinuousAt F x ∧ ContinuousAt D x := by
    obtain ⟨hm,hf⟩ := weights x hx
    have mx : ContinuousAt μ x := hm.continuousAt
    have wx : ContinuousAt w x := sw.continuous.continuousAt
    have g := grad_smooth (sw.contDiffAt (x:=x))
    have gp := grad_smooth hf
    have wm := grad_smooth hm
    have ww := ((dotCLM.contDiff.contDiffAt.comp x g).clm_apply g).continuousAt
    have ph := ((dotCLM.contDiff.contDiffAt.comp x gp).clm_apply gp).continuousAt
    have mix := ((dotCLM.contDiff.contDiffAt.comp x gp).clm_apply g).continuousAt
    have e : ContinuousAt E x := mx.mul ww
    have z : ContinuousAt Z x := (mx.mul ph).mul (wx.pow 2)
    have f : ContinuousAt F x := ((div_smooth g).continuousAt.sub (continuousAt_const.mul mix)).add
      ((ph.sub (div_smooth gp).continuousAt).mul wx)
    have m : ContinuousAt (mass μ φ) x := (((div_smooth wm).continuousAt.div_const 2).add
      (((dotCLM.contDiff.contDiffAt.comp x gp).clm_apply wm).continuousAt)).add (mx.mul ph)
    exact ⟨e,z,f,(((mx.mul wx).mul f).add e).sub (m.mul (wx.pow 2))⟩
  have integr (f : Scalar) (cont : ∀ x ∈ tsupport w, ContinuousAt f x)
      (off : ∀ x ∉ tsupport w, f x = 0) : Integrable f := by
    apply integrate_near_test cw cont
    intro x hx
    filter_upwards [isClosed_tsupport (f:=w) |>.isOpen_compl |>.mem_nhds hx] with y hy using off y hy
  have ei := integr E (fun _ hx => (reg hx).1) (fun _ hx => by simp [E,(vanish hx).2.1])
  have zi := integr Z (fun _ hx => (reg hx).2.1) (fun _ hx => by simp [Z,(vanish hx).1])
  have fi := integr (fun x => (F x)^2) (fun _ hx => (reg hx).2.2.1.pow 2)
    (fun _ hx => by simp [(vanish hx).2.2])
  have di := integr D (fun _ hx => (reg hx).2.2.2)
    (fun _ hx => by simp [D,E,(vanish hx).1,(vanish hx).2.1])
  have point (x : V) : E x ≤ 5*Z x+(1/2)*(F x)^2+D x := by
    by_cases inTest : x ∈ tsupport w
    · obtain ⟨hr,hh,s,hs,cap,g⟩ := radial x inTest
      let r := cartLength (x-o)
      let h := k*r
      have energy : Z x = ((1+h)*s^2/r^4)*(w x)^2 := by
        dsimp only [Z]; rw [g]
        simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← length_sq]
        change (1+h)/r^2*((-s/r^2)*((-s/r^2)*r^2))*(w x)^2 = _
        field_simp [show r ≠ 0 from hr.ne']; ring
      obtain ⟨b,c⟩ := radial_recovery_constants hs hh cap
      have scaled {A B : ℝ} (ab : A ≤ B) : A/r^4*(w x)^2 ≤ B/r^4*(w x)^2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ab (pow_nonneg hr.le 4)) (sq_nonneg _)
      have m : mass μ φ x*(w x)^2 ≤ 4*Z x := by
        rw [radial_gradient_mass k s o x hr g,energy]
        exact (scaled b).trans_eq (by ring)
      have q : (μ x*w x)^2 ≤ 2*Z x := by
        rw [energy]
        change ((1+h)/r^2*w x)^2 ≤ _
        exact (show ((1+h)/r^2*w x)^2 = (1+h)^2/r^4*(w x)^2 by ring).le.trans
          ((scaled c).trans_eq (by ring))
      dsimp only [D]
      nlinarith only [m,q,sq_nonneg (μ x*w x+F x)]
    · obtain ⟨wz,gz,fz⟩ := vanish inTest
      simp [D,Z,E,wz,gz,fz]
  have cmp := integral_mono ei (((zi.const_mul 5).add (fi.const_mul (1/2))).add di) point
  change (∫ x, E x) ≤ ∫ x, 5*Z x+(1/2)*(F x)^2+D x at cmp
  have iz : Integrable (fun x => 5*Z x+(1/2)*(F x)^2) := (zi.const_mul 5).add (fi.const_mul (1/2))
  rwa [integral_add iz di,
    integral_add (zi.const_mul 5) (fi.const_mul (1/2)),integral_const_mul,integral_const_mul,zero,add_zero] at cmp

#print axioms actual_flat_conjugate
#print axioms flat_gradient_density
#print axioms flat_gradient_integrated
#print axioms flat_gradient_physical
#print axioms radial_recovery_constants
#print axioms physical_mu_laplacian
#print axioms radial_gradient_mass
#print axioms gradient_from_mass
end T1FlatGradient
