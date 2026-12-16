import QSR.EndpointProfile
import QSR.TokamakClock
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A normal-form parameter on a single Euclidean normal line through the
magnetic axis. The ambient Morse chart is not an input. -/
noncomputable section
namespace QSR.WeakScalar
open QSR.Target QSR.LocalJet Matrix Set Filter Metric MeasureTheory
open scoped Topology ContDiff Interval

private theorem deriv_smooth {f : ℝ→ℝ} {x : ℝ} (s : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x := by
  simpa only [←fderiv_deriv] using (s.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))

/-- Taylor's integral remainder gives a smooth quadratic quotient right
through the critical point, with its factor of one half verified. -/
theorem smooth_quadratic_factor {f : ℝ→ℝ} (smooth : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y)
    (critical : deriv f 0=0) :
    ∃ Q : ℝ→ℝ, (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ Q t) ∧ Q 0=deriv (deriv f) 0 / 2 ∧
      ∀ᶠ y in 𝓝 0, f y=f 0+y^2*Q y := by
  let L := fun q : ℝ×ℝ => (1-q.2)*deriv (deriv f) (q.1*q.2)
  let Q := fun y : ℝ => ∫ s in (0:ℝ)..1, L (y,s)
  obtain ⟨r,rp,near⟩ := Metric.mem_nhds_iff.mp smooth
  have within {y s : ℝ} (hy : y∈ball 0 r) (hs : s∈uIcc (0:ℝ) 1) : y*s∈ball 0 r := by
    have bounds : 0≤s ∧ s≤1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1),mem_Icc] using hs
    simp only [mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg bounds.1]
    exact (mul_le_of_le_one_right (abs_nonneg y) bounds.2).trans_lt (by simpa [Real.dist_eq] using hy)
  have integrand (y) (hy : y∈ball 0 r) (s) (hs : s∈uIcc (0:ℝ) 1) : ContDiffAt ℝ ∞ L (y,s) :=
    (contDiffAt_const.sub contDiffAt_snd).mul ((deriv_smooth (deriv_smooth (near (within hy hs)))).comp
      (y,s) (contDiffAt_fst.mul contDiffAt_snd))
  refine ⟨Q,?_,?_,?_⟩
  · filter_upwards [ball_mem_nhds (0:ℝ) rp] with y hy using tokamak_fixed_interval_integral_smooth isOpen_ball integrand hy
  · simp only [Q,L,zero_mul,intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun s : ℝ => s) intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const,integral_id]
    norm_num
    ring
  · filter_upwards [ball_mem_nhds (0:ℝ) rp] with y hy
    let T := fun s : ℝ => f (y*s)+(1-s)*y*deriv f (y*s)
    have d (s) (hs : s∈uIcc (0:ℝ) 1) : HasDerivAt T (y^2*L (y,s)) s := by
      have sf : ContDiffAt ℝ ∞ f (y*s) := near (within hy hs)
      have yd : HasDerivAt (fun t : ℝ => y*t) y s := by simpa using (hasDerivAt_id s).const_mul y
      have h1 := (sf.differentiableAt (by simp)).hasDerivAt.comp s yd
      have h2 := ((deriv_smooth sf).differentiableAt (by simp)).hasDerivAt.comp s yd
      have d1 := h1.add ((((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul_const y).mul h2)
      convert d1 using 1
      dsimp [L]
      ring
    have ci : ContinuousOn (fun s => y^2*L (y,s)) (uIcc (0:ℝ) 1) :=
      continuousOn_const.mul (fun s hs => ((integrand y hy s hs).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
    have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt d ci.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at eqn
    simp only [T,mul_one,mul_zero,sub_self,zero_mul,add_zero,critical] at eqn
    change f y=f 0+y^2*(∫ s in (0:ℝ)..1, L (y,s))
    linarith

/-- One-dimensional smooth Morse normalization. Both the local parameter
and its inverse have a nonvanishing derivative at the critical point. -/
theorem one_dimensional_morse_parameter {f : ℝ→ℝ} (smooth : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y)
    (critical : deriv f 0=0) (nondeg : deriv (deriv f) 0≠0) :
    ∃ (ε : ℝ) (g : ℝ→ℝ), (ε=1 ∨ ε= -1) ∧ g 0=0 ∧
      (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ g t) ∧ deriv g 0≠0 ∧
      ∀ᶠ t in 𝓝 0, f (g t)=f 0+ε*t^2 := by
  obtain ⟨Q,sq,eqQ,factor⟩ := smooth_quadratic_factor smooth critical
  obtain ⟨ε,unit,qpos⟩ : ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧ 0<ε*Q 0 := by
    rcases lt_or_gt_of_ne nondeg with neg|pos
    · exact ⟨-1,Or.inr rfl,by rw [eqQ]; linarith⟩
    · exact ⟨1,Or.inl rfl,by rw [eqQ]; linarith⟩
  let d : ℝ→ℝ := fun t => Real.sqrt (ε*Q t)
  let T : ℝ→ℝ := fun t => t*d t
  have t0 : T 0=0 := zero_mul _
  have pos : ∀ᶠ t in 𝓝 0, 0<ε*Q t := (continuousAt_const.mul sq.self_of_nhds.continuousAt).eventually (Ioi_mem_nhds qpos)
  have ds : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ d t := by
    filter_upwards [sq,pos] with t s p using (contDiffAt_const.mul s).sqrt p.ne'
  have ts : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ T t := ds.mono fun t ht => contDiffAt_id.mul ht
  have dt : HasDerivAt T (d 0) 0 := by
    simpa only [id_eq,zero_mul,zero_add,one_mul,add_zero] using
      (hasDerivAt_id (0:ℝ)).mul (ds.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have nz := (Real.sqrt_pos.mpr qpos).ne'
  let ep := ts.self_of_nhds.toPartialHomeomorph T (dt.hasFDerivAt_equiv nz) (by simp)
  have src : 0∈ep.source := ts.self_of_nhds.mem_toPartialHomeomorph_source .. 
  have target : (0:ℝ)∈ep.target := by simpa only [show ep 0=T 0 from rfl,t0] using ep.map_source src
  have g0 : ep.symm 0=0 := by simpa only [show ep 0=T 0 from rfl,t0] using ep.left_inv src
  have near : Tendsto ep.symm (𝓝 0) (𝓝 0) := by simpa only [g0] using (ep.continuousAt_symm target).tendsto
  have slope : ContinuousAt (deriv T) 0 := (deriv_smooth ts.self_of_nhds).continuousAt
  have ns := slope.eventually_ne (dt.deriv.trans_ne nz)
  have gs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ ep.symm t := by
    filter_upwards [near.eventually ts,near.eventually ns,ep.open_target.mem_nhds target] with t sm n m
    exact ep.contDiffAt_symm m ((sm.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv n) sm
  have right : T ∘ ep.symm =ᶠ[𝓝 (0:ℝ)] id := by
    filter_upwards [ep.open_target.mem_nhds target] with t ht using ep.right_inv ht
  have dv := (g0.symm ▸ dt).comp 0 (gs.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have de : d 0 * deriv ep.symm 0=1 := by simpa only [g0] using (dv.congr_of_eventuallyEq right.symm).unique (hasDerivAt_id 0)
  refine ⟨ε,ep.symm,unit,g0,gs,fun zero => by simp [zero] at de,?_⟩
  filter_upwards [near.eventually factor,near.eventually pos,right] with t eq p inverse
  have sqr := Real.sq_sqrt p.le
  change T (ep.symm t)=t at inverse
  calc
    _=f 0+ep.symm t ^2*Q (ep.symm t) := eq
    _=f 0+ε*(T (ep.symm t))^2 := by
      change _=f 0+ε*(ep.symm t*Real.sqrt (ε*Q (ep.symm t)))^2
      rw [mul_pow,sqr]
      rcases unit with rfl|rfl <;> ring
    _=_ := by rw [inverse]

open private ray_jet from QSR.EndpointProfile

/-- The quadratic Hessian assumption along one specified normal line
produces an actual regular parametrized physical curve through the axis. -/
theorem physical_axis_normal_ray {Ω : Set V} {B : Field} {p ψ : Scalar} (ho : Domain Ω)
    (flux : Flux Ω B p ψ) {x v : V} (hx : x∈Ω) (crit : grad ψ x=0)
    (hess : v ⬝ᵥ fderiv ℝ (grad ψ) x v≠0) :
    ∃ (ε : ℝ) (X : ℝ→V), (ε=1 ∨ ε= -1) ∧ X 0=x ∧
      (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ X t ∧ X t∈Ω) ∧ deriv X 0≠0 ∧
      ∀ᶠ t in 𝓝 0, ψ (X t)=ψ x+ε*t^2 := by
  let l := fun t : ℝ => x+t • v
  have l0 : l 0=x := by simp [l]
  have ls : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have near : Tendsto l (𝓝 0) (𝓝 x) := l0 ▸ ls.continuous.continuousAt.tendsto
  let f := ψ ∘ l
  have sm : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t := by
    filter_upwards [near.eventually (ho.isOpen.mem_nhds hx)] with t ht using
      (smoothAt_of_near flux.smoothFlux (subset_closure ht)).comp t ls.contDiffAt
  have ψs := smoothAt_of_near flux.smoothFlux (subset_closure hx)
  obtain ⟨_,df,ddf⟩ := ray_jet (v:=v)
    (ψs.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) crit
  obtain ⟨ε,g,unit,g0,gs,gn,fEq⟩ := one_dimensional_morse_parameter (f:=f) sm df (ddf.deriv.trans_ne hess)
  have at0 : (l ∘ g) 0=x := by simp [g0,l0]
  have dg := (gs.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have geo (t) : HasDerivAt l v t := by simpa [l] using (((hasDerivAt_id t).smul_const v).const_add x)
  have velocity := (geo (g 0)).scomp 0 dg
  have nz : v≠0 := by intro e; simp [e] at hess
  have hits : Tendsto (l ∘ g) (𝓝 0) (𝓝 x) := at0 ▸ (ls.contDiffAt.comp 0 gs.self_of_nhds).continuousAt.tendsto
  refine ⟨ε,l ∘ g,unit,at0,?_,velocity.deriv.trans_ne (smul_ne_zero gn nz),?_⟩
  · filter_upwards [gs,hits.eventually (ho.isOpen.mem_nhds hx)] with t st ht using ⟨ls.contDiffAt.comp t st,ht⟩
  · simpa only [f,Function.comp_apply,l0] using fEq

/-- At every critical point of the original closed domain the embedded
axis and the definite transverse Hessian supply one of the preceding rays. -/
theorem flux_critical_normal_ray {Ω : Set V} {B : Field} {p ψ : Scalar} (ho : Domain Ω)
    (flux : Flux Ω B p ψ) {x : V} (hx : x∈closure Ω) (crit : grad ψ x=0) :
    ∃ (ε : ℝ) (X : ℝ→V), (ε=1 ∨ ε= -1) ∧ X 0=x ∧
      (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ X t ∧ X t∈Ω) ∧ deriv X 0≠0 ∧
      ∀ᶠ t in 𝓝 0, ψ (X t)=ψ x+ε*t^2 := by
  obtain ⟨γ,_,inn,axes,definite⟩ := flux.axis
  obtain ⟨s,rfl⟩ := (axes _ hx).1 crit
  let t := deriv γ s
  obtain ⟨v,vn,orth⟩ : ∃ v : V, v≠0 ∧ t ⬝ᵥ v=0 := by
    by_cases h : t 0=0
    · refine ⟨![1,0,0],fun e => ?_,by simp [dotProduct,Fin.sum_univ_three,h]⟩
      have z := congrFun e 0
      norm_num at z
    · refine ⟨![-t 1,t 0,0],fun e => ?_,by simp [dotProduct,Fin.sum_univ_three]; ring⟩
      exact h (by simpa using congrFun e 1)
  apply physical_axis_normal_ray (v:=v) ho flux (inn (mem_range_self s)) crit
  rw [dotProduct_comm]
  rcases definite s with pos|neg
  · exact (pos v vn orth).ne'
  · exact (neg v vn orth).ne

#print axioms flux_critical_normal_ray
#print axioms smooth_quadratic_factor
#print axioms one_dimensional_morse_parameter
#print axioms physical_axis_normal_ray
end QSR.WeakScalar
