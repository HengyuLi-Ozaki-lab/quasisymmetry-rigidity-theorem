import QSR.AxisPressure
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Regularity of an arbitrary pressure profile at an interior regular flux value. -/
noncomputable section
namespace QSR.RegularProfile
open Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p ψ : E → ℝ} {P : ℝ → ℝ} {x : E} {n : WithTop ℕ∞}

/-- Smooth local factorization through a regular scalar map forces the same
regularity on the profile. Its values away from the local image are arbitrary. -/
theorem contDiffAt_of_factor (hn : 1 ≤ n) (hp : ContDiffAt ℝ n p x)
    (hψ : ContDiffAt ℝ n ψ x) (regular : fderiv ℝ ψ x ≠ 0)
    (factor : p =ᶠ[𝓝 x] P ∘ ψ) : ContDiffAt ℝ n P (ψ x) := by
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ ψ x v ≠ 0 := by
    by_contra! h
    exact regular (ContinuousLinearMap.ext h)
  let l := fun s : ℝ => x+s • v
  have lz : l 0 = x := by simp [l]
  have dl : HasDerivAt l v 0 := by
    simpa [l] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have ls : ContDiff ℝ n l := contDiff_const.add (contDiff_id.smul contDiff_const)
  let f := ψ ∘ l
  have fz : f 0 = ψ x := congrArg ψ lz
  have fs : ContDiffAt ℝ n f 0 := (lz.symm ▸ hψ).comp 0 ls.contDiffAt
  have hd : HasDerivAt f (fderiv ℝ ψ x v) 0 := by
    have aux := ((lz.symm ▸ hψ).differentiableAt hn).hasFDerivAt.comp_hasDerivAt 0 dl
    rw [lz] at aux
    exact aux
  have he := hd.hasFDerivAt_equiv hv
  let g := fs.localInverse he hn
  have g0 : g (f 0) = 0 := fs.localInverse_apply_image he hn
  have gs : ContDiffAt ℝ n g (f 0) := fs.to_localInverse he hn
  have right : ∀ᶠ y in 𝓝 (f 0), f (g y) = y :=
    (fs.hasStrictFDerivAt' he hn).eventually_right_inverse
  have loc : (l ∘ g) (f 0) = x := by simp [g0,lz]
  have sectionSmooth : ContDiffAt ℝ n (l ∘ g) (f 0) := ls.contDiffAt.comp _ gs
  have sectionNear : Tendsto (l ∘ g) (𝓝 (f 0)) (𝓝 x) := loc ▸ sectionSmooth.continuousAt
  rw [← fz]
  apply ((loc.symm ▸ hp).comp _ sectionSmooth).congr_of_eventuallyEq
  filter_upwards [sectionNear.eventually factor,right] with y hy hy'
  change P y = p (l (g y))
  exact (congrArg P hy'.symm).trans hy.symm

/-- With the profile derivative established, the ordinary Fréchet chain rule
holds at the regular point. -/
theorem fderiv_of_factor (hn : 1 ≤ n) (hp : ContDiffAt ℝ n p x)
    (hψ : ContDiffAt ℝ n ψ x) (regular : fderiv ℝ ψ x ≠ 0)
    (factor : p =ᶠ[𝓝 x] P ∘ ψ) :
    fderiv ℝ p x = deriv P (ψ x) • fderiv ℝ ψ x := by
  have hP := (contDiffAt_of_factor hn hp hψ regular factor).differentiableAt hn
  have hc := hP.hasDerivAt.comp_hasFDerivAt x (hψ.differentiableAt hn).hasFDerivAt
  exact (hc.congr_of_eventuallyEq factor).fderiv

#print axioms contDiffAt_of_factor
#print axioms fderiv_of_factor
end QSR.RegularProfile

namespace QSR.Target
open QSR.LocalJet QSR.RegularProfile Filter Set Matrix
open scoped Topology ContDiff

/-- Every actual pressure profile from Flux is smooth at an interior regular value. -/
theorem regular_pressure_profile {Ω : Set V} {B : Field} {p ψ : Scalar} {P : ℝ → ℝ} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hF : Flux Ω B p ψ) (hx : x ∈ Ω)
    (hp : ∀ y ∈ closure Ω, p y = P (ψ y)) (regular : fderiv ℝ ψ x ≠ 0) :
    ContDiffAt ℝ ∞ P (ψ x) ∧ fderiv ℝ p x = deriv P (ψ x) • fderiv ℝ ψ x := by
  have hsm := smoothAt_of_near hE.smoothP (subset_closure hx)
  have hf := smoothAt_of_near hF.smoothFlux (subset_closure hx)
  have factor : p =ᶠ[𝓝 x] P ∘ ψ := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using hp y (subset_closure hy)
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top)
  exact ⟨contDiffAt_of_factor hn hsm hf regular factor, fderiv_of_factor hn hsm hf regular factor⟩

/-- The same arbitrary physical profile is smooth on an open interval
around the regular value, simultaneously at all orders. -/
theorem regular_pressure_profile_interval {Ω : Set V} {B : Field} {p ψ : Scalar}
    {P : ℝ → ℝ} {x : V} (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hF : Flux Ω B p ψ)
    (hx : x ∈ Ω) (hp : ∀ y ∈ closure Ω, p y = P (ψ y)) (regular : fderiv ℝ ψ x ≠ 0) :
    ∃ l r : ℝ, ψ x ∈ Ioo l r ∧ ContDiffOn ℝ ∞ P (Ioo l r) := by
  have hf := smoothAt_of_near hF.smoothFlux (subset_closure hx)
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hlin : (fderiv ℝ ψ x).toLinearMap ≠ 0 := by
    intro h
    apply regular
    ext v
    exact LinearMap.congr_fun h v
  have hmap := (hf.hasStrictFDerivAt hn).map_nhds_eq_of_surj
    (Module.Dual.range_eq_top_of_ne_zero hlin)
  have hc : ContinuousAt (fderiv ℝ ψ) x :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have near : ∀ᶠ s in 𝓝 (ψ x), ContDiffAt ℝ ∞ P s := by
    rw [← hmap, Filter.eventually_map]
    filter_upwards [hΩ.isOpen.mem_nhds hx, hc.eventually_ne regular] with y hy hr
    exact (regular_pressure_profile hΩ hE hF hy hp hr).1
  obtain ⟨l,r,hm,hsub⟩ := near.exists_Ioo_subset
  exact ⟨l,r,hm,fun y hy => (show ContDiffAt ℝ ∞ P y from hsub hy).contDiffWithinAt⟩

/-- The pressure and flux differentials are linearly dependent on the whole closed domain. -/
theorem pressure_flux_proportional_on_closure {Ω : Set V} {B : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hF : Flux Ω B p ψ) (hx : x ∈ closure Ω)
    (v w : V) :
    fderiv ℝ p x v * fderiv ℝ ψ x w = fderiv ℝ ψ x v * fderiv ℝ p x w := by
  let A : V → ℝ := fun y => fderiv ℝ p y v * fderiv ℝ ψ y w
  let C : V → ℝ := fun y => fderiv ℝ ψ y v * fderiv ℝ p y w
  have cont {f : Scalar} (hf : SmoothNear (closure Ω) f) (u : V) :
      ContinuousOn (fun y => fderiv ℝ f y u) (closure Ω) := by
    intro y hy
    have h := (smoothAt_of_near hf hy).fderiv_right (m := 0) (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ u).continuous.continuousAt.comp h.continuousAt).continuousWithinAt
  have closed : IsClosed {y ∈ closure Ω | A y = C y} :=
    isClosed_closure.isClosed_eq ((cont hE.smoothP v).mul (cont hF.smoothFlux w))
      ((cont hF.smoothFlux v).mul (cont hE.smoothP w))
  apply (closure_minimal (s := Ω) (t := {y ∈ closure Ω | A y = C y}) ?_ closed hx).2
  intro y hy
  refine ⟨subset_closure hy,?_⟩
  change fderiv ℝ p y v * fderiv ℝ ψ y w = fderiv ℝ ψ y v * fderiv ℝ p y w
  by_cases zero : fderiv ℝ ψ y = 0
  · simp [zero]
  obtain ⟨P,hP⟩ := hF.pressureProfile
  rw [(regular_pressure_profile hΩ hE hF hy hP zero).2]
  simp [mul_assoc,mul_left_comm]

/-- At noncritical pressure points, the two kernels coincide up to the boundary. -/
theorem pressure_kernel_eq_flux_kernel_closure {Ω : Set V} {B : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hF : Flux Ω B p ψ) (hx : x ∈ closure Ω)
    (noncritical : fderiv ℝ p x ≠ 0) (v : V) :
    fderiv ℝ p x v = 0 ↔ fderiv ℝ ψ x v = 0 := by
  have regular : fderiv ℝ ψ x ≠ 0 := by
    intro h
    have gz : grad ψ x = 0 := by funext i; simp [grad,h]
    have gp := axis_pressure_gradient_zero hΩ hE.smoothP hF hx gz
    apply noncritical
    ext w
    simp [← eval_grad,gp]
  have witness {L : V →L[ℝ] ℝ} (h : L ≠ 0) : ∃ w, L w ≠ 0 := by
    by_contra! hzero
    exact h (ContinuousLinearMap.ext hzero)
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := witness noncritical
    have eq := pressure_flux_proportional_on_closure hΩ hE hF hx v w
    simpa [hz,hw] using eq.symm
  · intro hz
    obtain ⟨w,hw⟩ := witness regular
    have eq := pressure_flux_proportional_on_closure hΩ hE hF hx v w
    simpa [hz,hw] using eq

/-- At any noncritical pressure point the pressure and flux differentials have
the same kernel, including every specified field direction. -/
theorem pressure_kernel_eq_flux_kernel {Ω : Set V} {B : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hF : Flux Ω B p ψ) (hx : x ∈ Ω)
    (noncritical : fderiv ℝ p x ≠ 0) (v : V) :
    fderiv ℝ p x v = 0 ↔ fderiv ℝ ψ x v = 0 :=
  pressure_kernel_eq_flux_kernel_closure hΩ hE hF (subset_closure hx) noncritical v

#print axioms regular_pressure_profile
#print axioms regular_pressure_profile_interval
#print axioms pressure_kernel_eq_flux_kernel
#print axioms pressure_flux_proportional_on_closure
#print axioms pressure_kernel_eq_flux_kernel_closure
end QSR.Target
