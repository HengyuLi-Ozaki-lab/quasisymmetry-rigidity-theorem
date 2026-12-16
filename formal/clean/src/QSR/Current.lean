import QSR.FromTarget
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Derivatives of the current field and transport on an actual integral curve. -/
noncomputable section
namespace QSR.Current

open QSR.LocalJet QSR.Target Matrix Filter Set
open scoped ContDiff Topology

def current (B : Field) (x : V) : V := curl (fieldJet B x)

private def entry (i j : Fin 3) : (V →L[ℝ] V) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ V (basisVec i))

private def curlL : (V →L[ℝ] V) →L[ℝ] V :=
  ContinuousLinearMap.pi ![entry 1 2 - entry 2 1, entry 2 0 - entry 0 2,
    entry 0 1 - entry 1 0]

private theorem current_eq (B : Field) : current B = curlL ∘ fderiv ℝ B := by
  funext x i
  fin_cases i <;> rfl

private theorem current_hasFDerivAt {B : Field} {x : V} (hB : ContDiffAt ℝ 2 B x) :
    HasFDerivAt (current B) (curlL.comp (fderiv ℝ (fderiv ℝ B) x)) x := by
  rw [current_eq]
  exact curlL.hasFDerivAt.comp x
    ((hB.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt

theorem current_smoothAt {B : Field} {x : V} (hB : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (current B) x := by
  rw [current_eq]
  exact curlL.contDiff.contDiffAt.comp x (hB.fderiv_right (m := ∞) (by simp))

theorem current_differentiableAt {B : Field} {x : V} (hB : ContDiffAt ℝ 2 B x) :
    DifferentiableAt ℝ (current B) x := (current_hasFDerivAt hB).differentiableAt

theorem div_current_zero {B : Field} {x : V} (hB : ContDiffAt ℝ 2 B x) :
    (fieldJet (current B) x).trace = 0 := by
  let H := fun i j : Fin 3 => fderiv ℝ (fderiv ℝ B) x (basisVec i) (basisVec j)
  have hs (i j k : Fin 3) : H i j k = H j i k :=
    congrFun (hB.isSymmSndFDerivAt (by simp) (basisVec i) (basisVec j)) k
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag, fieldJet,
    (current_hasFDerivAt hB).fderiv]
  change (H 0 1 2 - H 0 2 1) + (H 1 2 0 - H 1 0 2) + (H 2 0 1 - H 2 1 0) = 0
  rw [hs 0 1 2, hs 0 2 1, hs 1 2 0]
  ring

theorem commutes_of_cross_grad {F G : Field} {s : Scalar} {x : V}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (hs : ContDiffAt ℝ 2 s x)
    (dF : (fieldJet F x).trace = 0) (dG : (fieldJet G x).trace = 0)
    (he : (fun y => F y ×₃ G y) =ᶠ[𝓝 x] grad s) :
    fderiv ℝ F x (G x) = fderiv ℝ G x (F x) := by
  have hj : fieldJet (fun y => F y ×₃ G y) x = fieldJet (grad s) x := by
    unfold fieldJet
    rw [he.fderiv_eq]
  have hz := curl_grad hs
  rw [← hj, fieldJet_cross hF hG, curl_cross_identity, dF, dG] at hz
  exact sub_eq_zero.mp (by simpa [bracket, eval_fieldJet] using hz)

private theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

theorem equilibrium_current_commutes {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hx : x ∈ Ω) :
    fderiv ℝ (current B) x (B x) = fderiv ℝ B x (current B x) := by
  have hcl := subset_closure hx
  have hb := (smoothAt_of_near hE.smoothB hcl).of_le two_le_infty
  apply commutes_of_cross_grad (s := p) (current_hasFDerivAt hb).differentiableAt
      (hb.differentiableAt one_le_two) ((smoothAt_of_near hE.smoothP hcl).of_le two_le_infty)
      (div_current_zero hb) (hE.divZero x hx)
  filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using hE.force y hy

theorem interior_current_commutators {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ Ω) :
    fderiv ℝ (current B) x (u x) = fderiv ℝ u x (current B x) ∧
    fderiv ℝ (current B) x (B x) = fderiv ℝ B x (current B x) := by
  have hcl := subset_closure hx
  have hb := (smoothAt_of_near hE.smoothB hcl).of_le two_le_infty
  have hu := (smoothAt_of_near hQ.smoothU hcl).of_le two_le_infty
  have hdot : ContDiffAt ℝ 2 (fun y => u y ⬝ᵥ B y) x := by
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hu i).mul (contDiffAt_pi.mp hb i)
  refine ⟨Eq.symm ?_, equilibrium_current_commutes hΩ hE hx⟩
  apply commutes_of_cross_grad (hu.differentiableAt one_le_two)
      (current_hasFDerivAt hb).differentiableAt hdot (hQ.divZero x hx) (div_current_zero hb)
  filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
  rw [← cross_anticomm (current B y) (u y)]
  change -(curl (fieldJet B y) ×₃ u y) = _
  rw [eq_neg_of_add_eq_zero_left (hQ.covectorEq y hy), neg_neg]

/-- On a B-integral curve where the current is parallel, its proportionality
factor is constant. No differentiability of the given factor is required. -/
theorem ratio_constant_on_orbit {Ω : Set V} {B : Field} {p : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (γ : ℝ → V) (c : ℝ → ℝ)
    (hin : ∀ t, γ t ∈ Ω) (hflow : ∀ t, HasDerivAt γ (B (γ t)) t)
    (hpar : ∀ t, current B (γ t) = c t • B (γ t)) :
    (∀ t, HasDerivAt c 0 t) ∧ ∀ s t, c s = c t := by
  have hc (t : ℝ) : HasDerivAt c 0 t := by
    have hx := subset_closure (hin t)
    have hne := hE.nonzero _ hx
    have hb := (smoothAt_of_near hE.smoothB hx).of_le two_le_infty
    have hb' := (hb.differentiableAt one_le_two).hasFDerivAt.comp_hasDerivAt t (hflow t)
    have hj' := (current_hasFDerivAt hb).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hflow t)
    obtain ⟨i, hi⟩ : ∃ i, B (γ t) i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have db := (hasFDerivAt_apply (𝕜 := ℝ) i (B (γ t))).comp_hasDerivAt t hb'
    have dj := (hasFDerivAt_apply (𝕜 := ℝ) i (current B (γ t))).comp_hasDerivAt t hj'
    have hdiff : DifferentiableAt ℝ c t := by
      apply (dj.differentiableAt.div db.differentiableAt hi).congr_of_eventuallyEq
      filter_upwards [db.continuousAt.eventually_ne hi] with s hs
      change c s = current B (γ s) i / B (γ s) i
      exact (eq_div_iff hs).mpr (congrFun (hpar s) i).symm
    have hp : (current B ∘ γ) = fun s => c s • (B ∘ γ) s := funext hpar
    have same := hj'.unique (hp ▸ hdiff.hasDerivAt.smul hb')
    have hcross := equilibrium_current_commutes hΩ hE (hin t)
    rw [hcross, hpar t, map_smul] at same
    have hzero : deriv c t • B (γ t) = 0 := by
      apply add_left_cancel (a := c t • fderiv ℝ B (γ t) (B (γ t)))
      simpa using same.symm
    have hderiv := (smul_eq_zero.mp hzero).resolve_right hne
    simpa only [hderiv] using hdiff.hasDerivAt
  exact ⟨hc, is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt)
    (fun t => (hc t).deriv)⟩

#print axioms div_current_zero
#print axioms equilibrium_current_commutes
#print axioms interior_current_commutators
#print axioms ratio_constant_on_orbit

end QSR.Current
