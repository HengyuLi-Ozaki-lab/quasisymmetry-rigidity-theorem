import QSR.FromTarget
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace QSR.FluxTransport

open QSR.LocalJet QSR.Target Matrix Set Filter
open scoped Topology ContDiff

def strength (B : Field) (x : V) : ℝ := B x ⬝ᵥ B x
def alongB (B : Field) (x : V) : ℝ := fderiv ℝ (strength B) x (B x)
def transport (B : Field) (c : ℝ) (x : V) : V :=
  (1 / (c * alongB B x)) • (B x ×₃ grad (strength B) x)

/-- Lψ = ψ-a from the original field equations and a pointwise affine profile.
Both factors in the definition of L are required to be nonzero. -/
theorem flux_transport {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V} {c a : ℝ}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ Ω)
    (hc : c ≠ 0) (hg : alongB B x ≠ 0) (hC : B x ⬝ᵥ u x = c * (a - ψ x)) :
    fderiv ℝ ψ x (transport B c x) = ψ x - a := by
  have hu : grad (strength B) x ⬝ᵥ u x = 0 :=
    (dotProduct_comm _ _).trans ((eval_grad _ _ _).trans (interior_identities hΩ hE hQ hx).2.2.1)
  have hb : grad (strength B) x ⬝ᵥ B x = alongB B x :=
    (dotProduct_comm _ _).trans (eval_grad _ _ _)
  rw [← eval_grad, transport, smul_dotProduct, ← hQ.crossEq x hx, cross_dot_cross,
    hu, hb, hC, smul_eq_mul]
  field_simp [hc, hg]
  ring

/-- For commuting K,L, differentiating Lψ = ψ-a gives L(Kψ) = Kψ at
the point. All directional derivatives are ambient Fréchet derivatives. -/
theorem differentiated_transport {K L : Field} {ψ : Scalar} {a : ℝ} {x : V}
    (hk : DifferentiableAt ℝ K x) (hl : DifferentiableAt ℝ L x) (hψ : ContDiffAt ℝ 2 ψ x)
    (hc : fderiv ℝ K x (L x) = fderiv ℝ L x (K x))
    (he : (fun y => fderiv ℝ ψ y (L y)) =ᶠ[𝓝 x] fun y => ψ y - a) :
    fderiv ℝ (fun y => fderiv ℝ ψ y (K y)) x (L x) = fderiv ℝ ψ x (K x) := by
  have hd := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hswap : fderiv ℝ (fun y => fderiv ℝ ψ y (K y)) x (L x) =
      fderiv ℝ (fun y => fderiv ℝ ψ y (L y)) x (K x) := by
    rw [fderiv_clm_apply hd hk, fderiv_clm_apply hd hl]
    change fderiv ℝ ψ x (fderiv ℝ K x (L x)) + fderiv ℝ (fderiv ℝ ψ) x (L x) (K x) =
      fderiv ℝ ψ x (fderiv ℝ L x (K x)) + fderiv ℝ (fderiv ℝ ψ) x (K x) (L x)
    rw [hc, hψ.isSymmSndFDerivAt (by simp) (L x) (K x)]
  rw [hswap, he.fderiv_eq, fderiv_sub_const]

/-- With the derivative direction as row index, right multiplication by A
acts on vectors, and left multiplication by A acts on covectors. -/
theorem cross_trace (A : Jet) (p q : V) :
    (p ×₃ q) ᵥ* A + (A *ᵥ p) ×₃ q + p ×₃ (A *ᵥ q) = A.trace • (p ×₃ q) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.vecMul, Matrix.mulVec]
  fin_cases i <;> simp [Matrix.vecMul, Matrix.mulVec, Matrix.trace, Matrix.diag,
    cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem covector_jet (b w : V) (db dw : Jet) :
    q3 b w db dw = w ᵥ* db + dw *ᵥ b := by
  funext i
  fin_cases i <;> simp [q3, curl, dotGrad, Matrix.vecMul, Matrix.mulVec,
    cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- Smoothness and both preservation equations are required on a neighbourhood
when taking the derivative of W(|B|²)=0. The divergence is used only at x. -/
def PreservesAt (B W : Field) (y : V) : Prop :=
  DifferentiableAt ℝ B y ∧ DifferentiableAt ℝ W y ∧
  fderiv ℝ B y (W y) = fderiv ℝ W y (B y) ∧
  curl (fieldJet B y) ×₃ W y + grad (fun z => B z ⬝ᵥ W z) y = 0

theorem preservation_values {B W : Field} {x : V} (hi : PreservesAt B W x) :
    fderiv ℝ B x (W x) = -(fieldJet W x *ᵥ B x) ∧
    fderiv ℝ (strength B) x (W x) = 0 := by
  obtain ⟨hb, hw, hcomm, hq⟩ := hi
  have hq' : q3 (B x) (W x) (fieldJet B x) (fieldJet W x) = 0 := by
    simpa [q3, ← grad_dot hb hw] using hq
  have hbr : bracket (B x) (W x) (fieldJet B x) (fieldJet W x) = 0 := by
    simp [bracket, eval_fieldJet, hcomm]
  constructor
  · rw [covector_jet, eval_fieldJet] at hq'
    exact eq_neg_of_add_eq_zero_left hq'
  · change fderiv ℝ (fun z => B z ⬝ᵥ B z) x (W x) = 0
    rw [eval_strength hb, norm_transport_identity, hq', hbr]
    simp

private theorem smooth_strength {B : Field} {x : V} (hb : ContDiffAt ℝ 2 B x) :
    ContDiffAt ℝ 2 (strength B) x :=
  ContDiffAt.sum (s := Finset.univ) fun i _ => (contDiffAt_pi.mp hb i).mul (contDiffAt_pi.mp hb i)

private theorem alongB_diff {B : Field} {x : V} (hb : ContDiffAt ℝ 2 B x) :
    DifferentiableAt ℝ (alongB B) x :=
  (((smooth_strength hb).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply
    (hb.differentiableAt one_le_two)

theorem grad_transport {h : Scalar} {W : Field} {x : V} (hs : ContDiffAt ℝ 2 h x)
    (hw : DifferentiableAt ℝ W x) (he : (fun y => fderiv ℝ h y (W y)) =ᶠ[𝓝 x] fun _ => 0) :
    DifferentiableAt ℝ (grad h) x ∧ fderiv ℝ (grad h) x (W x) = -(fieldJet W x *ᵥ grad h x) := by
  have hd := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hg : HasFDerivAt (grad h) (coordGradient.comp (fderiv ℝ (fderiv ℝ h) x)) x :=
    coordGradient.hasFDerivAt.comp x hd.hasFDerivAt
  refine ⟨hg.differentiableAt, ?_⟩
  have zeroDer := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hd hw, fderiv_const] at zeroDer
  funext i
  have hi := DFunLike.congr_fun zeroDer (basisVec i)
  change fderiv ℝ h x (fderiv ℝ W x (basisVec i)) +
    fderiv ℝ (fderiv ℝ h) x (basisVec i) (W x) = 0 at hi
  rw [hg.fderiv]
  change fderiv ℝ (fderiv ℝ h) x (W x) (basisVec i) = -(fieldJet W x i ⬝ᵥ grad h x)
  rw [hs.isSymmSndFDerivAt (by simp) (W x) (basisVec i), eval_grad]
  exact eq_neg_of_add_eq_zero_right hi

/-- A volume-preserving infinitesimal symmetry of B and its metric covector
commutes with the explicit characteristic field L at nonzero λg. Preservation
of g is derived by differentiating W(h)=0 and commuting W with B. -/
theorem transport_commutes {B W : Field} {x : V} {c : ℝ} (hb : ContDiffAt ℝ 2 B x)
    (hi : ∀ᶠ y in 𝓝 x, PreservesAt B W y) (hdiv : (fieldJet W x).trace = 0)
    (hc : c ≠ 0) (hg : alongB B x ≠ 0) :
    DifferentiableAt ℝ (transport B c) x ∧
    fderiv ℝ (transport B c) x (W x) = fderiv ℝ W x (transport B c x) := by
  let H := strength B
  let N : Field := fun y => B y ×₃ grad H y
  let m : ℝ → ℝ := fun z => 1 / (c*z)
  have hh := smooth_strength hb
  have hd := (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  obtain ⟨hB, hW, hBW, _⟩ := hi.self_of_nhds
  have hcB := (preservation_values hi.self_of_nhds).1
  have he : (fun y => fderiv ℝ H y (W y)) =ᶠ[𝓝 x] fun _ => 0 :=
    hi.mono fun _ hk => (preservation_values hk).2
  obtain ⟨hdh, hcH⟩ := grad_transport hh hW he
  have hgd : DifferentiableAt ℝ (alongB B) x := alongB_diff hb
  have hg0 : fderiv ℝ (alongB B) x (W x) = 0 := by
    have hz := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (B x)
    rw [fderiv_clm_apply hd hW, fderiv_const] at hz
    change fderiv ℝ H x (fderiv ℝ W x (B x)) +
      fderiv ℝ (fderiv ℝ H) x (B x) (W x) = 0 at hz
    unfold alongB
    rw [fderiv_clm_apply hd hB]
    change fderiv ℝ H x (fderiv ℝ B x (W x)) + fderiv ℝ (fderiv ℝ H) x (W x) (B x) = 0
    rwa [hBW, hh.isSymmSndFDerivAt (by simp) (W x) (B x)]
  have hn := crossCLM.hasFDerivAt_of_bilinear hB.hasFDerivAt hdh.hasFDerivAt
  have hN : DifferentiableAt ℝ N x := hn.differentiableAt
  have hcommN : fderiv ℝ N x (W x) = fderiv ℝ W x (N x) := by
    change fderiv ℝ (fun y => crossCLM (B y) (grad H y)) x (W x) = _
    rw [hn.fderiv]
    change B x ×₃ fderiv ℝ (grad H) x (W x) + fderiv ℝ B x (W x) ×₃ grad H x = _
    rw [hcB, hcH, ← eval_fieldJet]
    have ht := cross_trace (fieldJet W x) (B x) (grad H x)
    rw [hdiv, zero_smul] at ht
    simp only [map_neg, LinearMap.neg_apply]
    change _ = (B x ×₃ grad H x) ᵥ* fieldJet W x
    rw [add_assoc] at ht
    have heq := eq_neg_of_add_eq_zero_left ht
    rw [heq]
    abel
  have hm : DifferentiableAt ℝ m (alongB B x) :=
    (differentiableAt_const (1 : ℝ)).div ((differentiableAt_const c).mul differentiableAt_id)
      (mul_ne_zero hc hg)
  have hmg := hm.comp x hgd
  have hm0 : fderiv ℝ (m ∘ alongB B) x (W x) = 0 := by
    rw [fderiv_comp x hm hgd, ContinuousLinearMap.comp_apply, hg0, map_zero]
  refine ⟨hmg.smul hN, ?_⟩
  change fderiv ℝ (fun y => (m ∘ alongB B) y • N y) x (W x) =
    fderiv ℝ W x ((m ∘ alongB B) x • N x)
  rw [fderiv_smul hmg hN, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, hm0, zero_smul, add_zero, map_smul, hcommN]

/-- In an interior neighbourhood with affine profile, the derivative Wψ obeys
the characteristic equation whenever W preserves B, its covector and volume. -/
theorem flux_discrepancy_transport {Ω : Set V} {B u W : Field} {p ψ : Scalar} {x : V} {c a : ℝ}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ Ω)
    (hi : ∀ᶠ y in 𝓝 x, PreservesAt B W y) (hdiv : (fieldJet W x).trace = 0)
    (hc : c ≠ 0) (hg : alongB B x ≠ 0)
    (hC : ∀ᶠ y in 𝓝 x, B y ⬝ᵥ u y = c * (a - ψ y)) :
    fderiv ℝ (fun y => fderiv ℝ ψ y (W y)) x (transport B c x) = fderiv ℝ ψ x (W x) := by
  have hcl := subset_closure hx
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hb := (smoothAt_of_near hE.smoothB hcl).of_le h2
  have hs := (smoothAt_of_near hQ.flux.smoothFlux hcl).of_le h2
  obtain ⟨hl, hcomm⟩ := transport_commutes hb hi hdiv hc hg
  apply differentiated_transport hi.self_of_nhds.2.1 hl hs hcomm.symm
  filter_upwards [hΩ.isOpen.mem_nhds hx, (alongB_diff hb).continuousAt.eventually_ne hg, hC]
    with y hy hgy hCy
  exact flux_transport hΩ hE hQ hy hc hgy hCy

/-- A second strong QS pair supplies all three invariances of W directly. -/
theorem second_QS_discrepancy_transport {Ω : Set V} {B u W : Field} {p ψ φ : Scalar}
    {x : V} {c a : ℝ} (hΩ : Domain Ω) (hE : Equilibrium Ω B p)
    (hQ : StrongQS Ω B p ψ u) (hW : StrongQS Ω B p φ W) (hx : x ∈ Ω)
    (hc : c ≠ 0) (hg : alongB B x ≠ 0)
    (hC : ∀ᶠ y in 𝓝 x, B y ⬝ᵥ u y = c * (a - ψ y)) :
    fderiv ℝ (fun y => fderiv ℝ ψ y (W y)) x (transport B c x) = fderiv ℝ ψ x (W x) := by
  apply flux_discrepancy_transport hΩ hE hQ hx _ (hW.divZero x hx) hc hg hC
  filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
  have hcl := subset_closure hy
  refine ⟨(smoothAt_of_near hE.smoothB hcl).differentiableAt (by simp),
    (smoothAt_of_near hW.smoothU hcl).differentiableAt (by simp),
    sub_eq_zero.mp (interior_identities hΩ hE hW hy).2.1, ?_⟩
  have he : (fun z => B z ⬝ᵥ W z) = (fun z => W z ⬝ᵥ B z) := funext fun z => dotProduct_comm _ _
  rw [he]
  exact hW.covectorEq y hy

/-- Explicit solution on any convex time set, including one-sided endpoints.
The solution need not have an extension solving the equation off that set. -/
theorem characteristic_solution {I : Set ℝ} (hI : Convex ℝ I) (f : ℝ → ℝ)
    (hf : ∀ t ∈ I, HasDerivWithinAt f (f t) I t) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f y = Real.exp (y - x) * f x := by
  have hz (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun s => f s / Real.exp s) 0 I t := by
    simpa using (hf t ht).div (Real.hasDerivAt_exp t).hasDerivWithinAt (Real.exp_ne_zero t)
  have bound := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    hz (C := 0) (fun _ _ => by simp) hx hy
  have eqn : f y / Real.exp y = f x / Real.exp x := by
    simpa [← dist_eq_norm] using bound
  rw [Real.exp_sub]
  field_simp [Real.exp_ne_zero] at eqn ⊢
  linarith

theorem ratio_constant {I : Set ℝ} (hI : Convex ℝ I) (ψ D : ℝ → ℝ) (a : ℝ)
    (hψ : ∀ t ∈ I, HasDerivWithinAt ψ (ψ t - a) I t)
    (hD : ∀ t ∈ I, HasDerivWithinAt D (D t) I t)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hn : ψ x ≠ a) :
    ψ y ≠ a ∧ D y / (ψ y - a) = D x / (ψ x - a) := by
  have ep : ψ y - a = Real.exp (y - x) * (ψ x - a) :=
    characteristic_solution hI (fun t => ψ t - a) (fun t ht => (hψ t ht).sub_const a) hx hy
  have ed := characteristic_solution hI D hD hx hy
  have hn' := sub_ne_zero.mpr hn
  refine ⟨sub_ne_zero.mp (ep ▸ mul_ne_zero (Real.exp_ne_zero _) hn'), ?_⟩
  rw [ep, ed]
  field_simp [Real.exp_ne_zero, hn']
  ring

/-- Only negative-time continuation up to t₀ is assumed. The limit at
minus infinity together with constancy forces the initial discrepancy to vanish. -/
theorem zero_of_backward_limit (ψ D : ℝ → ℝ) (a t₀ : ℝ)
    (hψ : ∀ t ∈ Iic t₀, HasDerivWithinAt ψ (ψ t - a) (Iic t₀) t)
    (hD : ∀ t ∈ Iic t₀, HasDerivWithinAt D (D t) (Iic t₀) t)
    (hn : ψ t₀ ≠ a) (ht : Tendsto (fun t => D t / (ψ t - a)) atBot (𝓝 0)) :
    D t₀ = 0 := by
  have he : (fun t => D t / (ψ t - a)) =ᶠ[atBot] fun _ => D t₀ / (ψ t₀ - a) := by
    filter_upwards [eventually_le_atBot t₀] with t h
    exact (ratio_constant (convex_Iic _) ψ D a hψ hD (mem_Iic.mpr (le_refl t₀))
      (mem_Iic.mpr h) hn).2
  have eqn := tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds he
  exact (div_eq_zero_iff.mp eqn.symm).resolve_right (sub_ne_zero.mpr hn)

#print axioms flux_transport
#print axioms differentiated_transport
#print axioms cross_trace
#print axioms transport_commutes
#print axioms flux_discrepancy_transport
#print axioms second_QS_discrepancy_transport
#print axioms characteristic_solution
#print axioms ratio_constant
#print axioms zero_of_backward_limit

end QSR.FluxTransport
