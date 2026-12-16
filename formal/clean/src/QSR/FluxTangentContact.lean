import QSR.AxisStrength
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Fourth Cartesian contact with the straight tangent to the true magnetic axis. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.AxisHessian Matrix Filter Set
open scoped Topology ContDiff

/-- Fixed-direction differentiation in ambient Cartesian coordinates. -/
def fixedDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : V) (f : V → E) (x : V) : E := fderiv ℝ f x v

private abbrev scalarPair (F G : Field) : Scalar := fun y => F y ⬝ᵥ G y

private theorem ds_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} {x : V} (h : ContDiffAt ℝ ∞ f x) (v : V) :
    ContDiffAt ℝ ∞ (fixedDirection v f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem pair_smooth {F G : Field} {x : V}
    (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (scalarPair F G) x :=
  (dotCLM.contDiff.contDiffAt.comp x hf).clm_apply hg

private theorem ds_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V → E} {x : V} (e : f =ᶠ[𝓝 x] g) (v : V) :
    fixedDirection v f =ᶠ[𝓝 x] fixedDirection v g :=
  e.fderiv.mono fun _ h => congrArg (fun L : V →L[ℝ] E => L v) h

private theorem dpair {F G : Field} {x : V} (v : V)
    (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G x) :
    fixedDirection v (scalarPair F G) x =
      fixedDirection v F x ⬝ᵥ G x + F x ⬝ᵥ fixedDirection v G x := by
  change fderiv ℝ (fun y => dotCLM (F y) (G y)) x v = _
  rw [dotCLM.fderiv_of_bilinear (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  exact add_comm _ _

private theorem dadd {f g : Scalar} {x : V} (v : V)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    fixedDirection v (f+g) x = fixedDirection v f x + fixedDirection v g x := by
  exact congrArg (fun L : V →L[ℝ] ℝ => L v)
    (fderiv_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)))

private theorem pair2 {I : Set V} (ho : IsOpen I) {F G : Field}
    (hf : ∀ y ∈ I, ContDiffAt ℝ ∞ F y) (hg : ∀ y ∈ I, ContDiffAt ℝ ∞ G y)
    (a b x : V) (hx : x ∈ I) :
    fixedDirection a (fixedDirection b (scalarPair F G)) x =
      fixedDirection a (fixedDirection b F) x ⬝ᵥ G x +
      fixedDirection b F x ⬝ᵥ fixedDirection a G x +
      (fixedDirection a F x ⬝ᵥ fixedDirection b G x + F x ⬝ᵥ fixedDirection a (fixedDirection b G) x) := by
  have loc : fixedDirection b (scalarPair F G) =ᶠ[𝓝 x]
      scalarPair (fixedDirection b F) G + scalarPair F (fixedDirection b G) := by
    filter_upwards [ho.mem_nhds hx] with y hy using dpair b (hf y hy) (hg y hy)
  rw [(ds_congr loc a).eq_of_nhds, dadd a (pair_smooth (ds_smooth (hf x hx) b) (hg x hx))
    (pair_smooth (hf x hx) (ds_smooth (hg x hx) b)),
    dpair a (ds_smooth (hf x hx) b) (hg x hx), dpair a (hf x hx) (ds_smooth (hg x hx) b)]

private theorem triple_row {I : Set V} (ho : IsOpen I) {F G : Field}
    (hf : ∀ y ∈ I, ContDiffAt ℝ ∞ F y) (hg : ∀ y ∈ I, ContDiffAt ℝ ∞ G y)
    (a x : V) (hx : x ∈ I) (zero : scalarPair F G =ᶠ[𝓝 x] fun _ => 0)
    (fz : F x = 0) (dfz : fixedDirection a F x = 0) :
    fixedDirection a (fixedDirection a (fixedDirection a F)) x ⬝ᵥ G x +
      3 * (fixedDirection a (fixedDirection a F) x ⬝ᵥ fixedDirection a G x) = 0 := by
  let F₁ := fixedDirection a F
  let G₁ := fixedDirection a G
  have one : scalarPair F₁ G + scalarPair F G₁ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hx, ds_congr zero a] with y hy he
    rw [dpair a (hf y hy) (hg y hy)] at he
    simpa [fixedDirection] using he
  have near : fixedDirection a (scalarPair F₁ G) + fixedDirection a (scalarPair F G₁)
      =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hx, ds_congr one a] with y hy he
    rw [dadd a (pair_smooth (ds_smooth (hf y hy) a) (hg y hy))
      (pair_smooth (hf y hy) (ds_smooth (hg y hy) a))] at he
    simpa [fixedDirection] using he
  have eqn := (ds_congr near a).eq_of_nhds
  rw [dadd a (ds_smooth (pair_smooth (ds_smooth (hf x hx) a) (hg x hx)) a)
    (ds_smooth (pair_smooth (hf x hx) (ds_smooth (hg x hx) a)) a),
    pair2 ho (fun y hy => ds_smooth (hf y hy) a) hg a a x hx,
    pair2 ho hf (fun y hy => ds_smooth (hg y hy) a) a a x hx] at eqn
  simp only [fz,dfz,zero_dotProduct,add_zero,zero_add] at eqn
  have constant : fixedDirection a (fun _ : V => (0:ℝ)) x = 0 := by simp [fixedDirection]
  rw [constant] at eqn
  linarith

private theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

theorem hess_direction {ψ : Scalar} {x : V} (h : ContDiffAt ℝ ∞ ψ x) (a b : V) :
    fixedDirection b (grad ψ) x ⬝ᵥ a = fixedDirection a (grad ψ) x ⬝ᵥ b := by
  have hD := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ev (v w : V) : fixedDirection v (grad ψ) x ⬝ᵥ w =
      fderiv ℝ (fderiv ℝ ψ) x v w := by
    change (fderiv ℝ (coordGradient ∘ fderiv ℝ ψ) x v) ⬝ᵥ w = _
    rw [(coordGradient.hasFDerivAt.comp x hD.hasFDerivAt).fderiv,dotProduct_comm]
    change w ⬝ᵥ (fun i => (fderiv ℝ (fderiv ℝ ψ) x v) (basisVec i)) = _
    let L := fderiv ℝ (fderiv ℝ ψ) x v
    have g : (fun i => L (basisVec i)) = grad L x := by
      funext i
      simp [grad,L.hasFDerivAt.fderiv]
    rw [g,eval_grad,L.hasFDerivAt.fderiv]
  rw [ev,ev]
  exact h.isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using two_le_infty) _ _

private theorem ds_const_pair {F : Field} {x : V} (h : ContDiffAt ℝ ∞ F x) (a c : V) :
    fixedDirection a (fun y => F y ⬝ᵥ c) x = fixedDirection a F x ⬝ᵥ c := by
  have e := dpair (G := fun _ => c) a h contDiffAt_const
  simpa [fixedDirection] using e

/-- The fourth physical directional derivative on the straight tangent
equals three times the transverse Hessian on the magnetic acceleration. -/
theorem flux_fourth_tangent {Ω : Set V} {B : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    {x : V} (hx : x ∈ Ω) (crit : grad ψ x = 0) :
    let a := B x
    let b := fderiv ℝ B x a
    fixedDirection a (fixedDirection a (fixedDirection a (fixedDirection a ψ))) x =
      3 * (fderiv ℝ (grad ψ) x b ⬝ᵥ b) := by
  let a := B x
  let b := fderiv ℝ B x a
  let F := grad ψ
  have smoothΨ (y : V) (hy : y ∈ Ω) := smoothAt_of_near flux.smoothFlux (subset_closure hy)
  have hf (y : V) (hy : y ∈ Ω) : ContDiffAt ℝ ∞ F y :=
    coordGradient.contDiff.contDiffAt.comp y ((smoothΨ y hy).fderiv_right (m := ∞) (by simp))
  have hb (y : V) (hy : y ∈ Ω) := smoothAt_of_near hE.smoothB (subset_closure hy)
  have zero : scalarPair F B =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    exact (dotProduct_comm _ _).trans (flux.fieldTangent y hy)
  have ker : fixedDirection a F x = 0 := by
    apply field_in_hessian_kernel ((smoothΨ x hx).of_le two_le_infty) ((hb x hx).differentiableAt (by simp)) crit
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using flux.fieldTangent y hy
  have third := triple_row hΩ.isOpen hf hb a x hx zero crit ker
  have second := (ds_congr (ds_congr zero b) a).eq_of_nhds
  rw [pair2 hΩ.isOpen hf hb a b x hx, ker,show F x = 0 from crit] at second
  have z₂ : fixedDirection a (fixedDirection b (fun _ : V => (0:ℝ))) x = 0 := by
    have e : fixedDirection b (fun _ : V => (0:ℝ)) = fun _ => 0 := funext (fun y => by simp [fixedDirection])
    rw [e]
    simp [fixedDirection]
  simp only [zero_dotProduct,add_zero,zero_add,z₂] at second
  change fixedDirection a (fixedDirection b F) x ⬝ᵥ a + fixedDirection b F x ⬝ᵥ b = 0 at second
  have sym : (fun y => fixedDirection b F y ⬝ᵥ a) =ᶠ[𝓝 x]
      (fun y => fixedDirection a F y ⬝ᵥ b) := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using hess_direction (smoothΨ y hy) a b
  have eq := (ds_congr sym a).eq_of_nhds
  rw [ds_const_pair (ds_smooth (hf x hx) b),ds_const_pair (ds_smooth (hf x hx) a)] at eq
  rw [eq] at second
  change fixedDirection a (fixedDirection a (fixedDirection a F)) x ⬝ᵥ a +
      3*(fixedDirection a (fixedDirection a F) x ⬝ᵥ b) = 0 at third
  have gradEq : fixedDirection a ψ =ᶠ[𝓝 x] (fun y => F y ⬝ᵥ a) :=
    Eventually.of_forall (fun y => (eval_grad ψ y a).symm.trans (dotProduct_comm _ _))
  have next {G : Field} (reg : ∀ y ∈ Ω, ContDiffAt ℝ ∞ G y) :
      fixedDirection a (fun y => G y ⬝ᵥ a) =ᶠ[𝓝 x]
        (fun y => fixedDirection a G y ⬝ᵥ a) := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using ds_const_pair (reg y hy) a a
  have one := (ds_congr gradEq a).trans (next hf)
  have two := (ds_congr one a).trans (next (fun y hy => ds_smooth (hf y hy) a))
  have three := (ds_congr two a).trans (next (fun y hy => ds_smooth (ds_smooth (hf y hy) a) a))
  change fixedDirection a (fixedDirection a (fixedDirection a (fixedDirection a ψ))) x =
    3 * (fixedDirection b F x ⬝ᵥ b)
  rw [three.eq_of_nhds]
  linarith

/-- Every genuine strong-QS axis point has nonzero fourth derivative of its
original flux along the fixed Cartesian direction of the magnetic field. -/
theorem strongQS_fourth_tangent_ne_zero {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ Ω) (crit : grad ψ x = 0) :
    let a := B x
    fixedDirection a (fixedDirection a (fixedDirection a (fixedDirection a ψ))) x ≠ 0 := by
  dsimp only
  rw [flux_fourth_tangent hΩ hE input.flux hx crit]
  obtain ⟨γ,hγ,hin,hcrit,hdef⟩ := input.flux.axis
  obtain ⟨t,rfl⟩ := (hcrit _ (subset_closure hx)).mp crit
  have hg (s : ℝ) := (hcrit _ (subset_closure (hin (mem_range_self s)))).mpr (mem_range_self s)
  obtain ⟨orth,ne⟩ := axis_acceleration_normal_nonzero hΩ hE input hγ hin hg hdef t
  obtain ⟨c,scale⟩ := flux_axis_tangency hΩ hE input.flux hγ hin hg hdef t
  have cn : c ≠ 0 := by
    intro e
    exact hE.nonzero _ (subset_closure hx) (by simpa [e] using scale)
  conv_lhs at orth => lhs; rw [scale]
  rw [smul_dotProduct,smul_eq_mul] at orth
  have tangent := (mul_eq_zero.mp orth).resolve_left cn
  apply mul_ne_zero (by norm_num)
  rcases hdef t with pos | neg
  · exact (pos _ ne tangent).ne'
  · exact (neg _ ne tangent).ne


private theorem straight_derivative {f : Scalar} {x a : V} {t : ℝ}
    (h : ContDiffAt ℝ ∞ f (x + t • a)) :
    deriv (fun r : ℝ => f (x + r • a)) t = fixedDirection a f (x + t • a) := by
  have line : HasDerivAt (fun r : ℝ => x + r • a) a t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const a).const_add x
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t line).deriv

private theorem straight_iterate {I : Set V} (ho : IsOpen I) (x a : V) (n : ℕ)
    (f : Scalar) (hf : ∀ y ∈ I, ContDiffAt ℝ ∞ f y) (t : ℝ) (ht : x+t • a ∈ I) :
    iteratedDeriv n (fun r : ℝ => f (x+r • a)) t = (fixedDirection a)^[n] f (x+t • a) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',Function.iterate_succ_apply]
    have line : Continuous (fun r : ℝ => x+r • a) := continuous_const.add (continuous_id.smul continuous_const)
    have eqn : deriv (fun r : ℝ => f (x+r • a)) =ᶠ[𝓝 t] (fun r => fixedDirection a f (x+r • a)) := by
      filter_upwards [line.continuousAt (ho.mem_nhds ht)] with r hr using straight_derivative (hf _ hr)
    exact (eqn.iteratedDeriv_eq n).trans (ih _ (fun y hy => ds_smooth (hf y hy) a))

private theorem polynomial_iterate (n : ℕ) (P : Polynomial ℝ) (t : ℝ) :
    iteratedDeriv n (fun r => P.eval r) t = (Polynomial.derivative^[n] P).eval t := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    convert ih P.derivative using 2
    exact funext (fun r => (P.hasDerivAt r).deriv)

/-- Even the germ of the original flux on just one straight tangent has degree at least four
whenever it is represented by a one-variable polynomial. -/
theorem strongQS_tangent_polynomial_degree {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ Ω) (crit : grad ψ x = 0) (P : Polynomial ℝ)
    (trace : (fun r : ℝ => ψ (x+r • B x)) =ᶠ[𝓝 0] (fun r => P.eval r)) :
    4 ≤ P.natDegree := by
  by_contra! hd
  have h := straight_iterate hΩ.isOpen x (B x) 4 ψ
    (fun y hy => smoothAt_of_near input.flux.smoothFlux (subset_closure hy)) 0 (by simpa using hx)
  simp only [zero_smul,add_zero] at h
  have eqn := trace.iteratedDeriv_eq 4
  rw [polynomial_iterate,Polynomial.iterate_derivative_eq_zero hd,Polynomial.eval_zero] at eqn
  exact strongQS_fourth_tangent_ne_zero hΩ hE input hx crit (h.symm.trans eqn)

#print axioms strongQS_tangent_polynomial_degree
#print axioms flux_fourth_tangent
#print axioms strongQS_fourth_tangent_ne_zero
end QSR.Target
