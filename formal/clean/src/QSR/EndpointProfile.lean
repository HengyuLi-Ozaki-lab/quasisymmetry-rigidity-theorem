import QSR.AxisEnergyHessian
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! One-sided derivatives at a critical flux value, for arbitrary profile representatives. -/
noncomputable section
namespace QSR.EndpointProfile
open Set Filter QSR.Target QSR.LocalJet Matrix
open scoped Topology ContDiff

private theorem ray_image {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn f (Icc 0 b)) (mono : StrictMonoOn f (Icc 0 b)) :
    𝓝[>] (f 0) ≤ Filter.map f (𝓝[>] 0) := by
  intro S hS
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Filter.mem_map.mp hS)
  obtain ⟨t,ht,hta⟩ := exists_between (lt_min (show 0 < a from ha) hb)
  have tb := (lt_min_iff.mp hta).2.le
  have ft := mono (left_mem_Icc.mpr hb.le) (show t ∈ Icc 0 b from ⟨ht.le,tb⟩) ht
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨f t,ft,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := intermediate_value_Ioo ht.le (hc.mono (Icc_subset_Icc_right tb)) hy
  exact h ⟨hz.1,hz.2.trans (lt_min_iff.mp hta).1⟩

/-- At a strict quadratic minimum seen along one coordinate, an arbitrary
profile has a right derivative and its ordinary derivatives converge from
the right. The profile is constrained only by the local scalar equality. -/
theorem right_derivative_of_quadratic_factor {f g P : ℝ → ℝ} {a b : ℝ}
    (f2 : ContDiffAt ℝ 2 f 0) (g2 : ContDiffAt ℝ 2 g 0)
    (fz : deriv f 0 = 0) (gz : deriv g 0 = 0)
    (df : HasDerivAt (deriv f) a 0) (dg : HasDerivAt (deriv g) b 0) (apos : 0 < a)
    (eqn : g =ᶠ[𝓝 0] P ∘ f) :
    HasDerivWithinAt P (b/a) (Ici (f 0)) (f 0) ∧ Tendsto (deriv P) (𝓝[>] (f 0)) (𝓝 (b/a)) := by
  have sf : Tendsto (fun t : ℝ => t⁻¹ * deriv f t) (𝓝[>] 0) (𝓝 a) := by
    simpa [fz] using df.tendsto_slope_zero_right
  have sg : Tendsto (fun t : ℝ => t⁻¹ * deriv g t) (𝓝[>] 0) (𝓝 b) := by
    simpa [gz] using dg.tendsto_slope_zero_right
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < deriv f t := by
    filter_upwards [sf.eventually (lt_mem_nhds apos), self_mem_nhdsWithin] with t hg ht
    exact pos_of_mul_pos_right hg (inv_nonneg.mpr (show 0 < t from ht).le)
  have neigh := (f2.eventually (by norm_num)).and (g2.eventually (by norm_num))
  have allnear := ((neigh.and (eventually_eventually_nhds.mpr eqn)).filter_mono nhdsWithin_le_nhds).and pos
  obtain ⟨d,hd,hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp allnear
  obtain ⟨c,hc,cd⟩ := exists_between (show 0 < d from hd)
  have fc : ContinuousOn f (Icc 0 c) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst y; exact f2.continuousAt.continuousWithinAt
    · exact (hall ⟨h,hy.2.trans_lt cd⟩).1.1.1.continuousAt.continuousWithinAt
  have mono : StrictMonoOn f (Icc 0 c) := strictMonoOn_of_deriv_pos (convex_Icc _ _) fc (by
    rw [interior_Icc]; intro y hy; exact (hall ⟨hy.1,hy.2.trans cd⟩).2)
  have covers := ray_image hc fc mono
  have reg (t : ℝ) (ht : t ∈ Ioo 0 d) : DifferentiableAt ℝ P (f t) ∧
      deriv P (f t) = deriv g t / deriv f t := by
    obtain ⟨⟨⟨hf,hg⟩,matchG⟩,positive⟩ := hall ht
    have af : fderiv ℝ f t ≠ 0 := by
      intro h; exact positive.ne' (by rw [← fderiv_deriv,h]; rfl)
    have dp := (QSR.RegularProfile.contDiffAt_of_factor (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
      hg hf af matchG).differentiableAt (by norm_num)
    refine ⟨dp,(eq_div_iff positive.ne').mpr ?_⟩
    exact ((dp.hasDerivAt.comp t (hf.differentiableAt (by norm_num)).hasDerivAt).congr_of_eventuallyEq matchG).deriv.symm
  have ratio : Tendsto (fun t => deriv P (f t)) (𝓝[>] 0) (𝓝 (b/a)) := by
    apply (sg.div sf apos.ne').congr'
    filter_upwards [Ioo_mem_nhdsGT (show 0 < d from hd)] with t ht
    rw [(reg t ht).2]
    field_simp [ht.1.ne']
  have plim : Tendsto (deriv P) (𝓝[>] (f 0)) (𝓝 (b/a)) :=
    (show Tendsto (deriv P) (Filter.map f (𝓝[>] 0)) _ from tendsto_map'_iff.mpr ratio).mono_left covers
  refine ⟨?_,plim⟩
  let S := {t | DifferentiableAt ℝ P t}
  have hs : S ∈ 𝓝[>] (f 0) := by
    apply covers; apply Filter.mem_map.mpr
    filter_upwards [Ioo_mem_nhdsGT (show 0 < d from hd)] with t ht using (reg t ht).1
  have pcont : Tendsto P (𝓝[>] (f 0)) (𝓝 (P (f 0))) := by
    apply Tendsto.mono_left _ covers
    apply tendsto_map'_iff.mpr
    rw [← show g 0 = P (f 0) from eqn.self_of_nhds]
    exact (g2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (eqn.filter_mono nhdsWithin_le_nhds)
  obtain ⟨b',hb',sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  exact hasDerivWithinAt_Ici_of_tendsto_deriv (fun y hy => (sub hy : y ∈ S).differentiableWithinAt)
    (pcont.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)) (Ioo_mem_nhdsGT hb') plim

private theorem ray_jet {h : Scalar} {x v : V} (sm : ContDiffAt ℝ 2 h x)
    (zero : grad h x = 0) :
    let f := fun t : ℝ => h (x+t • v)
    ContDiffAt ℝ 2 f 0 ∧ deriv f 0 = 0 ∧
      HasDerivAt (deriv f) (v ⬝ᵥ fderiv ℝ (grad h) x v) 0 := by
  let l := fun t : ℝ => x+t • v
  have lz : l 0 = x := by simp [l]
  have dl (t : ℝ) : HasDerivAt l v t := by
    simpa [l] using (((hasDerivAt_id t).smul_const v).const_add x)
  have ls : ContDiff ℝ 2 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have sm' : ContDiffAt ℝ 2 h (l 0) := lz.symm ▸ sm
  have g : DifferentiableAt ℝ (grad h) x := coordGradient.differentiableAt.comp _
    ((sm.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)
  have near : deriv (h ∘ l) =ᶠ[𝓝 0] fun t => v ⬝ᵥ grad h (l t) := by
    filter_upwards [(dl 0).continuousAt.preimage_mem_nhds (sm'.eventually (by norm_num))] with t ht
    change ContDiffAt ℝ 2 h (l t) at ht
    rw [eval_grad]
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dl t)).deriv
  have d := (((dotCLM v).hasFDerivAt.comp _ (lz.symm ▸ g).hasFDerivAt).comp_hasDerivAt 0 (dl 0))
  refine ⟨sm'.comp 0 ls.contDiffAt,?_,?_⟩
  · change deriv (h ∘ l) 0 = 0
    simp [near.eq_of_nhds,lz,zero]
  · apply HasDerivAt.congr_of_eventuallyEq _ near
    simpa only [lz, ContinuousLinearMap.comp_apply, Function.comp_def] using d

/-- Every original pressure representative has a derivative at the axis end
from the physical side, and its open-side derivatives have the same limit.
Use `e = 1` at a minimum and `e = -1` at a maximum. -/
theorem axis_pressure_profile_endpoint {Ω : Set V} {B : Field} {p ψ : Scalar}
    {P : ℝ → ℝ} {x v : V} {e : ℝ} (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hf : Flux Ω B p ψ) (hx : x ∈ closure Ω) (axis : grad ψ x = 0)
    (pm : ∀ y ∈ closure Ω, p y = P (ψ y))
    (side : 0 < (v ⬝ᵥ fderiv ℝ (grad ψ) x v)/e) :
    let profile := fun s => P (ψ x + e*s)
    let slope := (v ⬝ᵥ fderiv ℝ (grad p) x v)/((v ⬝ᵥ fderiv ℝ (grad ψ) x v)/e)
    HasDerivWithinAt profile slope (Ici 0) 0 ∧ Tendsto (deriv profile) (𝓝[>] 0) (𝓝 slope) := by
  have en : e ≠ 0 := by intro h; simp [h] at side
  let l := fun t : ℝ => x+t • v
  let f := ψ ∘ l
  let g := p ∘ l
  let f₀ := fun t => (f t-ψ x)/e
  have lz : l 0 = x := by simp [l]
  have fz : f₀ 0 = 0 := by simp [f₀,f,lz]
  have two : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  obtain ⟨fs,fd,ff⟩ := ray_jet (v := v) ((smoothAt_of_near hf.smoothFlux hx).of_le two) axis
  obtain ⟨gs,gd,gg⟩ := ray_jet (v := v) ((smoothAt_of_near he.smoothP hx).of_le two)
    (axis_pressure_gradient_zero ho he.smoothP hf hx axis)
  change ContDiffAt ℝ 2 f 0 at fs
  change HasDerivAt (deriv f) _ 0 at ff
  change deriv f 0 = 0 at fd
  have f₀s : ContDiffAt ℝ 2 f₀ 0 := (fs.sub contDiffAt_const).div_const e
  have d₀ : deriv f₀ =ᶠ[𝓝 0] fun t => deriv f t / e := by
    filter_upwards [fs.eventually (by norm_num)] with t ht
    exact (((ht.differentiableAt (by norm_num)).hasDerivAt.sub_const (ψ x)).div_const e).deriv
  have f₀z : deriv f₀ 0 = 0 := by rw [d₀.eq_of_nhds,fd,zero_div]
  have f₀d := (ff.div_const e).congr_of_eventuallyEq d₀
  obtain ⟨_,_,hin,crit,_⟩ := hf.axis
  have inside := hin ((crit _ hx).mp axis)
  have dl : ContinuousAt l 0 := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have loc : g =ᶠ[𝓝 0] (fun s => P (ψ x + e*s)) ∘ f₀ := by
    filter_upwards [dl.preimage_mem_nhds (lz.symm ▸ ho.isOpen.mem_nhds inside)] with t ht
    change p (l t) = P (ψ x + e*((ψ (l t)-ψ x)/e))
    rw [pm _ (subset_closure ht)]
    congr 1; field_simp
  have res := right_derivative_of_quadratic_factor (g := g) f₀s gs f₀z gd f₀d gg side loc
  rwa [fz] at res

/-- The original flux has a single critical value along its whole embedded axis. -/
theorem flux_axis_value_constant {Ω : Set V} {B : Field} {p ψ : Scalar}
    (hf : Flux Ω B p ψ) {x y : V} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω)
    (zx : grad ψ x = 0) (zy : grad ψ y = 0) : ψ x = ψ y := by
  obtain ⟨γ,hγ,hin,crit,_⟩ := hf.axis
  obtain ⟨s,rfl⟩ := (crit _ hx).mp zx
  obtain ⟨t,rfl⟩ := (crit _ hy).mp zy
  have d (a : ℝ) : HasDerivAt (ψ ∘ γ) 0 a := by
    have ca := subset_closure (hin (mem_range_self a))
    have z := (crit _ ca).mpr (mem_range_self a)
    have ds := ((smoothAt_of_near hf.smoothFlux ca).differentiableAt (by simp)).hasFDerivAt
    have jet := ds.comp_hasDerivAt a (hγ.1.differentiable (by simp) a).hasDerivAt
    rwa [← eval_grad,z,dotProduct_zero] at jet
  exact is_const_of_deriv_eq_zero (fun a => (d a).differentiableAt) (fun a => (d a).deriv) s t

/-- At any two axis points, directions towards the same side of the flux
image have the same pressure-to-flux ratio of second variations. -/
theorem axis_pressure_second_variations {Ω : Set V} {B : Field} {p ψ : Scalar}
    {x y v w : V} (ho : Domain Ω) (he : Equilibrium Ω B p) (hf : Flux Ω B p ψ)
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) (zx : grad ψ x = 0) (zy : grad ψ y = 0)
    (sameSide : 0 < (w ⬝ᵥ fderiv ℝ (grad ψ) y w)/(v ⬝ᵥ fderiv ℝ (grad ψ) x v)) :
    (w ⬝ᵥ fderiv ℝ (grad p) y w)/(w ⬝ᵥ fderiv ℝ (grad ψ) y w) =
    (v ⬝ᵥ fderiv ℝ (grad p) x v)/(v ⬝ᵥ fderiv ℝ (grad ψ) x v) := by
  obtain ⟨P,pm⟩ := hf.pressureProfile
  let e := v ⬝ᵥ fderiv ℝ (grad ψ) x v
  have en : e ≠ 0 := by intro h; change 0 < _/e at sameSide; simp [h] at sameSide
  have right : 0 < e/e := by rw [div_self en]; norm_num
  have a := (axis_pressure_profile_endpoint (e := e) ho he hf hx zx pm right).2
  have b := (axis_pressure_profile_endpoint (e := e) ho he hf hy zy pm sameSide).2
  rw [← flux_axis_value_constant hf hx hy zx zy] at b
  have eqn := tendsto_nhds_unique b a
  change _ / (_ / e) = _ / (e/e) at eqn
  rw [div_self en,div_one,div_div_eq_mul_div] at eqn
  change _ = _ / e
  apply (eq_div_iff en).mpr
  rw [← eqn]; ring

#print axioms right_derivative_of_quadratic_factor
#print axioms axis_pressure_profile_endpoint
#print axioms flux_axis_value_constant
#print axioms axis_pressure_second_variations
end QSR.EndpointProfile
