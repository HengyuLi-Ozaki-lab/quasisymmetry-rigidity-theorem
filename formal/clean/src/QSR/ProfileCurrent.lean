import QSR.AxisIntrinsic
import QSR.RegularProfile

/-! Local profile derivatives determine the actual current up to and on the axis. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Current QSR.Rotation QSR.AxisHessian Matrix Set Filter
open scoped Topology ContDiff

private theorem factor_grad {f ψ : Scalar} {P : ℝ → ℝ} {x : V}
    (matchAt : f =ᶠ[𝓝 x] P ∘ ψ) (dp : DifferentiableAt ℝ P (ψ x))
    (dψ : DifferentiableAt ℝ ψ x) : grad f x = deriv P (ψ x) • grad ψ x := by
  have jet := (dp.hasDerivAt.comp_hasFDerivAt x dψ.hasFDerivAt).congr_of_eventuallyEq matchAt
  funext i
  exact DFunLike.congr_fun jet.fderiv (basisVec i)

private theorem reconstruct {b u j : V} {c p : ℝ} (hb : b ≠ 0) (reg : b ×₃ u ≠ 0)
    (force : j ×₃ b = p • (b ×₃ u)) (strong : j ×₃ u + c • (b ×₃ u) = 0) :
    j = (-c) • b - p • u := by
  let v := j + c • b + p • u
  have vb : v ×₃ b = 0 := by
    simp only [v, LinearMap.map_add₂, LinearMap.map_smul₂, cross_self, smul_zero, add_zero,
      force, ← cross_anticomm b u, smul_neg, add_neg_cancel]
  have vu : v ×₃ u = 0 := by
    simpa only [v, LinearMap.map_add₂, LinearMap.map_smul₂, cross_self, smul_zero, add_zero]
      using strong
  have bv : b ×₃ v = 0 := by rw [← cross_anticomm v b,vb,neg_zero]
  have nl : ¬ LinearIndependent ℝ ![b,v] :=
    fun h => (crossProduct_ne_zero_iff_linearIndependent.mpr h) bv
  rw [LinearIndependent.pair_iff' hb] at nl
  push_neg at nl
  obtain ⟨r,hr⟩ := nl
  rw [← hr,LinearMap.map_smul₂] at vu
  have rz := (smul_eq_zero.mp vu).resolve_right reg
  have vv : v = 0 := by simpa [rz] using hr.symm
  change j + c • b + p • u = 0 at vv
  calc
    j = -(c • b + p • u) := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using vv)
    _ = (-c) • b - p • u := by rw [neg_smul]; abel

/-- At every regular interior point only differentiability at the single
flux value is needed for the two local representatives. -/
theorem profile_current_regular {Ω : Set V} {B u : Field} {p ψ : Scalar}
    {P C : ℝ → ℝ} {x : V} (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (regular : grad ψ x ≠ 0)
    (pm : p =ᶠ[𝓝 x] P ∘ ψ) (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝 x] C ∘ ψ)
    (dp : DifferentiableAt ℝ P (ψ x)) (dc : DifferentiableAt ℝ C (ψ x)) :
    current B x = (-deriv C (ψ x)) • B x - deriv P (ψ x) • u x := by
  have ds := (smoothAt_of_near hq.flux.smoothFlux (subset_closure hx)).differentiableAt (by simp)
  have f := he.force x hx
  have s := hq.covectorEq x hx
  rw [factor_grad pm dp ds, ← hq.crossEq x hx] at f
  rw [factor_grad cm dc ds, ← hq.crossEq x hx] at s
  exact reconstruct (he.nonzero x (subset_closure hx)) (hq.crossEq x hx ▸ regular) f s

/-- Interior regular points of a genuine flux accumulate at every point
of the closure, including each critical axis point. -/
theorem flux_frequently_regular {Ω : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (hf : Flux Ω B p ψ) {x : V} (hx : x ∈ closure Ω) :
    ∃ᶠ y in 𝓝 x, y ∈ Ω ∧ grad ψ y ≠ 0 := by
  have smooth := smoothAt_of_near hf.smoothFlux hx
  have cg : ContinuousAt (grad ψ) x := coordGradient.continuous.continuousAt.comp
    (smooth.fderiv_right (m := ∞) (by simp)).continuousAt
  by_cases hz : grad ψ x = 0
  · obtain ⟨γ,hγ,hin,crit,definite⟩ := hf.axis
    obtain ⟨t,rfl⟩ := (crit _ hx).mp hz
    have inside := hin (mem_range_self t)
    have allzero (s : ℝ) : grad ψ (γ s) = 0 :=
      (crit _ (subset_closure (hin (mem_range_self s)))).mpr (mem_range_self s)
    have two := smooth.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    have tr := normal_hessian_trace_ne (hγ.2.1 t) (critical_tangent_kernel hγ two allzero) (definite t)
    by_contra! hn
    have zero : grad ψ =ᶠ[𝓝 (γ t)] fun _ => 0 := by
      filter_upwards [not_frequently.mp hn,ho.isOpen.mem_nhds inside] with y h hy
      simpa [hy] using h
    exact tr (by simp [fieldJet, Matrix.trace, Matrix.diag, zero.fderiv_eq])
  · exact (mem_closure_iff_frequently.mp hx).and_eventually (cg.eventually_ne hz)

private theorem match_inside {Ω : Set V} {f g : Scalar} {x : V} (ho : IsOpen Ω)
    (h : f =ᶠ[𝓝[Ω] x] g) : ∀ᶠ y in 𝓝 x, y ∈ Ω → f =ᶠ[𝓝 y] g := by
  have loc : ∀ᶠ y in 𝓝 x, y ∈ Ω → f y = g y := eventually_nhdsWithin_iff.mp h
  filter_upwards [eventually_eventually_nhds.mpr loc] with y same hy
  filter_upwards [same,ho.mem_nhds hy] with z eqn hz using eqn hz

private theorem profile_slope_continuous {f : ℝ → ℝ} {t : ℝ} (h : ContDiffAt ℝ 1 f t) :
    ContinuousAt (deriv f) t := by
  exact ((h.fderiv_right (m := 0) (by norm_num)).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).continuousAt

/-- The current formula on the entire closure. Both factorizations are
only assumed in a relative neighbourhood, and the profiles need only be
locally C¹ at the flux value of this particular point. -/
theorem profile_current_on_closure {Ω : Set V} {B u : Field} {p ψ : Scalar}
    {P C : ℝ → ℝ} {x : V} (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (pm : p =ᶠ[𝓝[Ω] x] P ∘ ψ)
    (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] x] C ∘ ψ)
    (p1 : ContDiffAt ℝ 1 P (ψ x)) (c1 : ContDiffAt ℝ 1 C (ψ x)) :
    current B x = (-deriv C (ψ x)) • B x - deriv P (ψ x) • u x := by
  have hs := (smoothAt_of_near hq.flux.smoothFlux hx).continuousAt
  have hb := smoothAt_of_near he.smoothB hx
  have hu := (smoothAt_of_near hq.smoothU hx).continuousAt
  have near : ∀ᶠ y in 𝓝 x, y ∈ Ω → grad ψ y ≠ 0 →
      current B y = (-deriv C (ψ y)) • B y - deriv P (ψ y) • u y := by
    filter_upwards [match_inside ho.isOpen pm,match_inside ho.isOpen cm,
      hs.tendsto.eventually (p1.eventually (by simp)),hs.tendsto.eventually (c1.eventually (by simp))]
      with y hp hc dp dc hy reg
    exact profile_current_regular he hq hy reg (hp hy) (hc hy)
      (dp.differentiableAt le_rfl) (dc.differentiableAt le_rfl)
  apply tendsto_nhds_unique_of_frequently_eq (current_smoothAt hb).continuousAt
    ((((profile_slope_continuous c1).comp hs).neg.smul hb.continuousAt).sub
      (((profile_slope_continuous p1).comp hs).smul hu))
  exact ((flux_frequently_regular ho hq.flux hx).and_eventually near).mono
    (fun y h => h.2 h.1.1 h.1.2)

/-- Vanishing of both axis-end slopes excludes any Killing output for this
input, and hence refutes the universally quantified conjecture. -/
theorem zero_profile_slopes_refute_ConjectureA {Ω : Set V} {B u : Field} {p ψ : Scalar}
    {P C : ℝ → ℝ} {x : V} (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (axis : grad ψ x = 0) (pm : p =ᶠ[𝓝[Ω] x] P ∘ ψ)
    (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] x] C ∘ ψ)
    (p1 : ContDiffAt ℝ 1 P (ψ x)) (c1 : ContDiffAt ℝ 1 C (ψ x))
    (zp : deriv P (ψ x) = 0) (zc : deriv C (ψ x) = 0) : ¬ ConjectureA := by
  apply axis_current_zero_refutes_ConjectureA ho he hq hx axis
  simpa only [zp,zc,neg_zero,zero_smul,sub_zero] using
    (profile_current_on_closure ho he hq hx pm cm p1 c1)

/-- On the axis the vector equation reduces to one scalar coefficient.
Its cancellation includes cases where both individual derivatives are nonzero. -/
theorem axis_profile_current_scalar {Ω : Set V} {B u : Field} {p ψ : Scalar}
    {P C : ℝ → ℝ} {x : V} (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (axis : grad ψ x = 0) (pm : p =ᶠ[𝓝[Ω] x] P ∘ ψ)
    (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] x] C ∘ ψ)
    (p1 : ContDiffAt ℝ 1 P (ψ x)) (c1 : ContDiffAt ℝ 1 C (ψ x)) :
    current B x = (-(deriv C (ψ x) + C (ψ x) * deriv P (ψ x) / (B x ⬝ᵥ B x))) • B x := by
  obtain ⟨_,_,hin,crit,_⟩ := hq.flux.axis
  have hxin := hin ((crit x hx).mp axis)
  have cmx : u x ⬝ᵥ B x = C (ψ x) :=
    ((match_inside ho.isOpen cm).self_of_nhds hxin).self_of_nhds
  obtain ⟨r,H,_,hH,geom⟩ := strongQS_axis_geometry ho he hq
  obtain ⟨par,str,_⟩ := geom x hx axis
  rw [par,smul_dotProduct,smul_eq_mul,str] at cmx
  rw [profile_current_on_closure ho he hq hx pm cm p1 c1,par,smul_smul,← sub_smul,← cmx,str]
  congr 1
  field_simp [hH.ne']
  ring

/-- A single weighted cancellation of the two axis-end slopes refutes A. -/
theorem cancelling_profile_slopes_refute_ConjectureA {Ω : Set V} {B u : Field}
    {p ψ : Scalar} {P C : ℝ → ℝ} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (axis : grad ψ x = 0) (pm : p =ᶠ[𝓝[Ω] x] P ∘ ψ)
    (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] x] C ∘ ψ)
    (p1 : ContDiffAt ℝ 1 P (ψ x)) (c1 : ContDiffAt ℝ 1 C (ψ x))
    (cancel : (B x ⬝ᵥ B x) * deriv C (ψ x) + C (ψ x) * deriv P (ψ x) = 0) :
    ¬ ConjectureA := by
  apply axis_current_zero_refutes_ConjectureA ho he hq hx axis
  change current B x = 0
  rw [axis_profile_current_scalar ho he hq hx axis pm cm p1 c1]
  have nonzero := dotProduct_self_eq_zero.not.mpr (he.nonzero x hx)
  have coeff : deriv C (ψ x) + C (ψ x) * deriv P (ψ x)/(B x ⬝ᵥ B x) = 0 := by
    field_simp [nonzero]
    linarith [cancel]
  rw [coeff,neg_zero,zero_smul]

#print axioms profile_current_regular
#print axioms flux_frequently_regular
#print axioms profile_current_on_closure
#print axioms zero_profile_slopes_refute_ConjectureA
#print axioms axis_profile_current_scalar
#print axioms cancelling_profile_slopes_refute_ConjectureA
end QSR.Target
