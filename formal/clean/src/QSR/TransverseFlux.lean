import QSR.MagneticLocalization
import QSR.RotationCurl

/-! Transverse transport by the physical field B × ∇(2p + |B|²). -/
noncomputable section
namespace QSR.TransverseFlux

open QSR.LocalJet QSR.Target QSR.Rotation QSR.FluxTransport QSR.RotationVariation
open QSR.RotationCurl Matrix Set Filter
open scoped Topology ContDiff

def transverse (B : Field) (p : Scalar) (x : V) : V :=
  B x ×₃ grad (totalPressure p B) x

def pairing (B u : Field) (x : V) : ℝ := B x ⬝ᵥ u x

private theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

private theorem smooth_total {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x ∈ Ω) : ContDiffAt ℝ 2 (totalPressure p B) x := by
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).of_le two_le_smooth
  have hp := (smoothAt_of_near he.smoothP (subset_closure hx)).of_le two_le_smooth
  have hh : ContDiffAt ℝ 2 (strength B) x :=
    ContDiffAt.sum (s := Finset.univ) fun i _ => (contDiffAt_pi.mp hb i).mul (contDiffAt_pi.mp hb i)
  exact (contDiffAt_const.mul hp).add hh

private theorem generator_total {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) : act u (totalPressure p B) x = 0 := by
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)
  have hp := (smoothAt_of_near he.smoothP (subset_closure hx)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (strength B) x := (dotCLM.differentiableAt.comp x hb).clm_apply hb
  have hu := interior_identities ho he hq hx
  have hup : fderiv ℝ p x (u x) = 0 := by
    by_cases h : fderiv ℝ p x = 0
    · simp [h]
    · exact (pressure_kernel_eq_flux_kernel ho he hq.flux hx h _).mpr hu.1
  change fderiv ℝ (fun y => 2 * p y + strength B y) x (u x) = 0
  rw [fderiv_add (hp.const_mul 2) hh, fderiv_const_mul hp]
  change 2 * fderiv ℝ p x (u x) + fderiv ℝ (strength B) x (u x) = 0
  rw [hup, show fderiv ℝ (strength B) x (u x) = 0 from hu.2.2.1]
  norm_num

/-- This identity follows from the original fields even at zeros of either factor. -/
theorem transverse_flux {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (hx : x ∈ Ω) :
    act (transverse B p) ψ x = -(pairing B u x) * act B (totalPressure p B) x := by
  have ht := generator_total ho he hq hx
  change fderiv ℝ ψ x (B x ×₃ grad (totalPressure p B) x) = _
  rw [← eval_grad, ← hq.crossEq x hx, cross_dot_cross]
  have hz := (dotProduct_comm _ _).trans ((eval_grad (totalPressure p B) x (u x)).trans ht)
  rw [hz, mul_zero, zero_sub, dotProduct_comm (grad _ _) (B x), eval_grad]
  simp [pairing, act]

/-- Along any differentiable curve with the physical transverse velocity the
flux has the stated nonzero ordinary derivative when Cg is nonzero. -/
theorem flux_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (hx : x ∈ Ω)
    {γ : ℝ → V} {t : ℝ} (atPoint : γ t = x)
    (velocity : HasDerivAt γ (transverse B p x) t)
    (nonzero : pairing B u x * act B (totalPressure p B) x ≠ 0) :
    HasDerivAt (ψ ∘ γ) (-(pairing B u x * act B (totalPressure p B) x)) t ∧
      deriv (ψ ∘ γ) t ≠ 0 := by
  have hp := (smoothAt_of_near hq.flux.smoothFlux (subset_closure hx)).differentiableAt (by simp)
  have hpc : DifferentiableAt ℝ ψ (γ t) := atPoint ▸ hp
  have hd := hpc.hasFDerivAt.comp_hasDerivAt t velocity
  rw [atPoint] at hd
  have h := transverse_flux ho he hq hx
  change fderiv ℝ ψ x (transverse B p x) = _ at h
  rw [h, neg_mul] at hd
  exact ⟨hd,hd.deriv.trans_ne (neg_ne_zero.mpr nonzero)⟩


/-- A punctured, two-sided neighborhood has flux displacements with the
strict crossing orientation given by -Cg. -/
theorem flux_crossing_sides {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (hx : x ∈ Ω)
    {γ : ℝ → V} {t : ℝ} (atPoint : γ t = x)
    (velocity : HasDerivAt γ (transverse B p x) t)
    (nonzero : pairing B u x * act B (totalPressure p B) x ≠ 0) :
    ∀ᶠ y in 𝓝[≠] t, 0 < ((ψ (γ y) - ψ x) / (y - t)) *
      (-(pairing B u x * act B (totalPressure p B) x)) := by
  let q := -(pairing B u x * act B (totalPressure p B) x)
  have derivAt : HasDerivAt (ψ ∘ γ) q t := (flux_crossing ho he hq hx atPoint velocity nonzero).1
  have limit := (hasDerivAt_iff_tendsto_slope.mp derivAt).mul
      (tendsto_const_nhds (x := q) (f := 𝓝[≠] t))
  have sq : 0 < q * q := mul_self_pos.mpr (neg_ne_zero.mpr nonzero)
  filter_upwards [limit.eventually (lt_mem_nhds sq)] with y hy
  simpa [slope_def_field,Function.comp_def,atPoint,q] using hy

/-- Rotation derivative of the physical transverse flux identity. The formula
uses the original pressure, flux, generator and corrected equilibrium variation.
No regular-value or nonvanishing-Cg assumption is required. -/
theorem rotation_transverse_flux {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (hx : x ∈ Ω)
    (a o : V) :
    let K' := K a o
    let T := totalPressure p B
    let Z := transverse B p
    let C := pairing B u
    let g := act B T
    let U := corrected K' B p
    act Z (act K' ψ) x = -(act K' C x) * g x - strength B x * act u (act K' T) x
      - C x * act U T x + g x * (U x ⬝ᵥ u x) := by
  let X := K a o
  let T := totalPressure p B
  let Z := transverse B p
  let C := pairing B u
  let g := act B T
  let s := act X T
  let W := variation X B
  let U := corrected X B p
  let q := act X p x / strength B x
  change act Z (act X ψ) x = -(act X C x) * g x - strength B x * act u s x
    - C x * act U T x + g x * (U x ⬝ᵥ u x)
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)
  have hu := (smoothAt_of_near hq.smoothU (subset_closure hx)).differentiableAt (by simp)
  have hψ := (smoothAt_of_near hq.flux.smoothFlux (subset_closure hx)).of_le two_le_smooth
  have hT : ContDiffAt ℝ 2 T x := smooth_total he hx
  have hd := (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hdR : DifferentiableAt ℝ (grad T) x := coordGradient.differentiableAt.comp x hd
  have hZ : DifferentiableAt ℝ Z x := (crossCLM.differentiableAt.comp x hb).clm_apply hdR
  have hX : DifferentiableAt ℝ X x :=
    (crossCLM a).differentiableAt.comp x (differentiableAt_id.sub_const o)
  have hC : DifferentiableAt ℝ C x := (dotCLM.differentiableAt.comp x hb).clm_apply hu
  have hg : DifferentiableAt ℝ g x := hd.clm_apply hb
  have heq : act Z ψ =ᶠ[𝓝 x] fun y => -(C y * g y) := by
    filter_upwards [ho.isOpen.mem_nhds hx] with y hy
    exact (transverse_flux ho he hq hy).trans (neg_mul _ _)
  have hprod : act X (act Z ψ) x = -(act X C x * g x + C x * act X g x) := by
    change fderiv ℝ (act Z ψ) x (X x) = _
    rw [heq.fderiv_eq, fderiv_neg, fderiv_mul hC hg]
    change -(C x * act X g x + g x * act X C x) = _
    ring
  have hz := RotationVariation.commutator hX hZ hψ
  have hkg : act X g x = act W T x + act B s x := RotationVariation.commutator hX hb hT
  have hvar : variation X Z x = W x ×₃ grad T x + B x ×₃ grad s x := by
    change variation (K a o) (fun y => B y ×₃ grad T y) x = _
    rw [variation_cross hb hdR, rotation_grad hT]
  have bt (v : V) : grad T x ⬝ᵥ v = fderiv ℝ T x v :=
    (dotProduct_comm _ _).trans (eval_grad _ _ _)
  have bs (v : V) : grad s x ⬝ᵥ v = fderiv ℝ s x v :=
    (dotProduct_comm _ _).trans (eval_grad _ _ _)
  have hvact : act (variation X Z) ψ x =
      -(W x ⬝ᵥ u x) * g x + strength B x * act u s x - C x * act B s x := by
    rw [act, ← eval_grad, hvar, ← hq.crossEq x hx, add_dotProduct,
      cross_dot_cross, cross_dot_cross, bt, bt, bs, bs]
    rw [show fderiv ℝ T x (u x) = 0 from generator_total ho he hq hx]
    change _ * 0 - _ * g x + (strength B x * act u s x - C x * act B s x) = _
    ring
  have hU : act U T x = act W T x + q * g x := by
    simp only [U, corrected, act, map_add, map_smul, smul_eq_mul]
    rfl
  have hdU : U x ⬝ᵥ u x = W x ⬝ᵥ u x + q * C x := by
    simp only [U, corrected, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rfl
  change act X (act Z ψ) x = act (variation X Z) ψ x + act Z (act X ψ) x at hz
  rw [hprod, hkg, hvact] at hz
  rw [hU, hdU]
  linarith only [hz]

#print axioms transverse_flux
#print axioms flux_crossing
#print axioms flux_crossing_sides
#print axioms rotation_transverse_flux
end QSR.TransverseFlux
